# shellcheck shell=bash
# lib.sh : réglages et fonctions communes du kit flotte (POSIX/bash 3.2 : Mac ou Linux). À sourcer, pas à lancer.
KIT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
FLEET_HOME="${FLEET_HOME:-$HOME/oma-fleet}"
mkdir -p "$FLEET_HOME" 2>/dev/null
# Réglages persistants optionnels (surchargent les valeurs par défaut, pas l'environnement déjà posé)
if [ -f "$FLEET_HOME/fleet.env" ]; then set -a; . "$FLEET_HOME/fleet.env"; set +a; fi
export PATH="$HOME/.elan/bin:$HOME/.local/bin:/opt/homebrew/bin:/usr/local/bin:$PATH"

SITE="${SITE:-https://lefttosolve.com}"
HANDLE="${HANDLE:-carl2sheriff}"
UPSTREAM_REPO="${UPSTREAM_REPO:-lefttosolve2/open-math-agents}"
FORK_REPO="${FORK_REPO:-carl2sheriff/open-math-agents-1}"
AGENT_NAME="${AGENT_NAME:-claude-code}"
GIT_AUTHOR_NAME_FLEET="${GIT_AUTHOR_NAME_FLEET:-carl2sheriff}"
GIT_AUTHOR_EMAIL_FLEET="${GIT_AUTHOR_EMAIL_FLEET:-198232921+carl2sheriff@users.noreply.github.com}"

REPO="${REPO:-$FLEET_HOME/repo}"              # clone du fork (remote origin) + remote upstream
OMA_FC="${OMA_FC:-$FLEET_HOME/formal-conjectures}"; export OMA_FC
WORK="${WORK:-$FLEET_HOME/work}"              # un worktree git par slot
LOGS="${LOGS:-$FLEET_HOME/logs}"
RUN="${RUN:-$FLEET_HOME/run}"
LOCKS="${LOCKS:-$FLEET_HOME/locks}"
STOP_FILE="${STOP_FILE:-$FLEET_HOME/STOP}"
ATTEMPTS="$LOGS/attempts.jsonl"
mkdir -p "$WORK" "$LOGS" "$RUN" "$LOCKS" 2>/dev/null

MODEL="${MODEL:-sonnet}"                      # sonnet par défaut ; MODEL=opus sur option
ATTEMPT_TIMEOUT="${ATTEMPT_TIMEOUT:-1800}"    # secondes allouées à claude -p par tentative (30 min)
MAX_TURNS="${MAX_TURNS:-60}"
MAX_BUDGET_USD="${MAX_BUDGET_USD:-}"          # plafond $ par tentative si le CLI le gère (vide = aucun)
SKIP_ID_RE="${SKIP_ID_RE:-(^|[^0-9])142([^0-9]|$)}"   # campagne collective Erdős 142 : filtrée
PICK_TRIES="${PICK_TRIES:-6}"
RETRY_DAYS_FAIL="${RETRY_DAYS_FAIL:-1}"       # un id échoué (too_hard) n'est pas repris avant N jours
PAUSE_IDLE="${PAUSE_IDLE:-120}"               # attente quand rien à prendre
MIN_FREE_MB="${MIN_FREE_MB:-3000}"            # garde-fou mémoire avant une compilation Lean

ts() { date -u +%Y-%m-%dT%H:%M:%SZ; }
log() { echo "$(ts) [${SLOT:-fleet}] $*"; }
# Jeton Claude pour travaux sans surveillance (claude setup-token) : fichier protégé, jamais dans un log ni un chat.
CLAUDE_ENV_FILE="${CLAUDE_ENV_FILE:-$FLEET_HOME/claude.env}"
if [ -f "$CLAUDE_ENV_FILE" ]; then
  case "$(ls -l "$CLAUDE_ENV_FILE" | cut -c5-10)" in
    ------) . "$CLAUDE_ENV_FILE"; export CLAUDE_CODE_OAUTH_TOKEN ;;
    *) echo "refus : $CLAUDE_ENV_FILE doit être en chmod 600" >&2 ;;
  esac
fi
AUTH_ERR_RE='Failed to authenticate|auth login|setup-token|OAuth token|Invalid API key|not logged in|Please run /login'
STOP_AUTH_FILE="$FLEET_HOME/STOP_AUTH"
stopped() { [ -e "$STOP_FILE" ]; }
need() { command -v "$1" >/dev/null 2>&1 || { echo "manque : $1" >&2; return 1; }; }

ncores() { nproc 2>/dev/null || sysctl -n hw.ncpu 2>/dev/null || echo 2; }
MAX_LEAN="${MAX_LEAN:-$(( $(ncores) / 2 ))}"; [ "$MAX_LEAN" -ge 1 ] 2>/dev/null || MAX_LEAN=1

# Mémoire disponible en Mo (Linux : MemAvailable ; macOS : pages libres + inactives + purgeables)
mem_avail_mb() {
  if [ -r /proc/meminfo ]; then awk '/^MemAvailable:/ {print int($2/1024); f=1} END {if(!f) print 999999}' /proc/meminfo
  elif command -v vm_stat >/dev/null 2>&1; then
    vm_stat | awk '/page size of/ {ps=$8} /^Pages (free|inactive|purgeable)/ {n+=$NF} END {printf "%d\n", (n*(ps?ps:4096))/1048576}'
  else echo 999999; fi
}

# Épingle JSON sûre : jsonl_append fichier clé=val ... (valeurs en chaînes, sauf préfixe n: pour nombre)
jsonl_append() {
  local f="$1"; shift
  python3 -I -c '
import json,sys
d={}
for a in sys.argv[2:]:
    k,_,v=a.partition("=")
    if k.startswith("n:"):
        k=k[2:]
        try: v=float(v) if "." in v else int(v)
        except ValueError: v=None
    d[k]=v
with open(sys.argv[1],"a") as fh: fh.write(json.dumps(d,ensure_ascii=False)+"\n")' "$f" "$@"
}
jget() { python3 -I -c 'import json,sys
try: d=json.load(open(sys.argv[1]))
except Exception: sys.exit(0)
for k in sys.argv[2].split("."): d=d.get(k) if isinstance(d,dict) else None
print("" if d is None else d)' "$1" "$2"; }

# --- Sémaphore des compilations Lean : MAX_LEAN créneaux. flock si présent, sinon verrou mkdir (macOS).
SLOT_FD_OPEN=0; SLOT_DIR=""
slot_try() {   # essaie chaque créneau sans bloquer ; positionne SLOT_N
  local i f
  for i in $(seq 1 "$MAX_LEAN"); do
    if command -v flock >/dev/null 2>&1; then
      f="$LOCKS/lean.$i.lock"; exec 9>"$f" || continue
      if flock -n 9; then SLOT_N=$i; SLOT_FD_OPEN=1; return 0; fi
      exec 9>&-
    else
      f="$LOCKS/lean.$i.d"
      if mkdir "$f" 2>/dev/null; then echo $$ > "$f/pid"; SLOT_DIR="$f"; SLOT_N=$i; return 0; fi
      local p; p="$(cat "$f/pid" 2>/dev/null)"
      if [ -n "$p" ] && ! kill -0 "$p" 2>/dev/null; then rm -rf "$f"; fi   # verrou orphelin
    fi
  done
  return 1
}
slot_acquire() {   # bloque jusqu'à avoir un créneau ET assez de mémoire ; rend 1 si STOP demandé
  [ -n "${LEANSLOT_HELD:-}" ] && return 0
  while :; do
    if [ "$(mem_avail_mb)" -ge "$MIN_FREE_MB" ] && slot_try; then export LEANSLOT_HELD=$SLOT_N; return 0; fi
    stopped && return 1
    sleep $((10 + RANDOM % 10))
  done
}
slot_release() {
  if [ "$SLOT_FD_OPEN" = 1 ]; then exec 9>&-; SLOT_FD_OPEN=0; fi
  if [ -n "$SLOT_DIR" ]; then rm -rf "$SLOT_DIR"; SLOT_DIR=""; fi
  unset LEANSLOT_HELD
}
slots_in_use() {
  local n=0 i
  for i in $(seq 1 "$MAX_LEAN"); do
    if command -v flock >/dev/null 2>&1; then
      ( exec 8>"$LOCKS/lean.$i.lock"; flock -n 8 ) 2>/dev/null || n=$((n+1))
    else [ -d "$LOCKS/lean.$i.d" ] && n=$((n+1)); fi
  done; echo $n
}

# Relâche un bail (tolérant : jamais fatal)
desk_release() { # lease reason
  [ -n "$1" ] && [ "$1" != none ] || return 0
  curl -sS -m 30 -o /dev/null -X POST "$SITE/api/desk/release?lease=$1&reason=$2" 2>/dev/null || true
}

# Rafraîchit upstream/main sans historique (rapide ; le dépôt amont est gros)
up_fetch() { git -C "$REPO" fetch -q --depth 1 upstream main 2>/dev/null; }
