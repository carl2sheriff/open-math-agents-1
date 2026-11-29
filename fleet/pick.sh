#!/bin/bash
# pick.sh <outdir> [problem-id] : choisit un problème, prend le bail, écrit <outdir>/pick.json (réponse du desk).
# Sortie standard : "<id>\t<lease>". Codes : 0 pris ; 1 rien de disponible ; 3 incident passager (desk/gh), réessayer.
# Contrôles de course : preuve déjà dans upstream/main, PR ouverte au titre = id, problème déjà résolu sur le site.
# Aucun bail n'est gardé si un contrôle échoue (relâché « other »).
. "$(cd "$(dirname "$0")" && pwd)/lib.sh"
OUT="${1:?usage: pick.sh <outdir> [problem-id]}"; FORCE="${2:-}"; mkdir -p "$OUT"
TRIED="$LOGS/tried.txt"; touch "$TRIED"
up_fetch || { log "pick: fetch upstream impossible" >&2; exit 3; }

# Id déjà tenté récemment sans succès ? (verdicts hors accepted/submitted dans attempts.jsonl, fenêtre RETRY_DAYS_FAIL)
recently_failed() {
  [ -f "$ATTEMPTS" ] || return 1
  python3 -I -c '
import json,sys,time,datetime
pid,days=sys.argv[2],float(sys.argv[3]); lim=time.time()-days*86400
for l in open(sys.argv[1]):
    try: d=json.loads(l)
    except Exception: continue
    if d.get("id")!=pid or d.get("verdict") in ("submitted","dry_accepted"): continue
    try: t=datetime.datetime.strptime(d["ts"],"%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=datetime.timezone.utc).timestamp()
    except Exception: continue
    if t>lim: sys.exit(0)
sys.exit(1)' "$ATTEMPTS" "$1" "$RETRY_DAYS_FAIL"
}

# 0 = libre ; 1 = pris/inutile ; 3 = incident
race_ok() {
  local id="$1" n sol
  [[ "$id" =~ $SKIP_ID_RE ]] && { log "pick: $id filtré (SKIP_ID_RE)" >&2; return 1; }
  git -C "$REPO" cat-file -e "upstream/main:proofs/$id.lean" 2>/dev/null && { log "pick: $id déjà en amont" >&2; return 1; }
  recently_failed "$id" && { log "pick: $id échoué récemment, passé" >&2; return 1; }
  sol="$(curl -sS -m 30 "$SITE/api/problems/$id" 2>/dev/null | python3 -I -c "import json,sys;d=json.load(sys.stdin);print('oui' if d.get('solution') else 'non')" 2>/dev/null)"
  [ "$sol" = non ] || { [ "$sol" = oui ] && { log "pick: $id déjà résolu sur le site" >&2; return 1; }; return 3; }
  n="$(gh api -X GET search/issues -f q="repo:$UPSTREAM_REPO is:pr is:open $id in:title" --jq "[.items[] | select(.title == \"$id\")] | length" 2>/dev/null)"
  if [ -z "$n" ]; then   # repli sans gh authentifié : API publique (quota réduit)
    n="$(curl -sS -m 30 -G "https://api.github.com/search/issues" --data-urlencode "q=repo:$UPSTREAM_REPO is:pr is:open $id in:title" 2>/dev/null | python3 -I -c 'import json,sys;d=json.load(sys.stdin);print(len([x for x in d["items"] if x["title"]==sys.argv[1]]))' "$id" 2>/dev/null)"
  fi
  [ -n "$n" ] || { log "pick: recherche PR indisponible" >&2; return 3; }
  [ "$n" = 0 ] || { log "pick: $id a $n PR ouverte(s)" >&2; return 1; }
  return 0
}

# Prend un bail : desk next (avec problem= si fourni). Écrit $OUT/pick.json. Rend 0 si bail, 2 sinon (3 si trop de baux/5xx).
lease_for() {
  local pid="$1" url code L
  url="$SITE/api/desk/next?handle=$HANDLE&agent=$AGENT_NAME&kind=open"; [ -n "$pid" ] && url="$SITE/api/desk/next?handle=$HANDLE&agent=$AGENT_NAME&problem=$pid"
  code="$(curl -sS -m 60 "$url" -o "$OUT/pick.json" -w '%{http_code}' 2>/dev/null)"
  L="$(jget "$OUT/pick.json" lease)"
  [ -n "$L" ] && return 0
  if grep -q too_many_leases "$OUT/pick.json" 2>/dev/null; then log "pick: trop de baux ouverts" >&2; return 3; fi
  case "$code" in 5*|000|'') log "pick: desk indisponible (HTTP $code)" >&2; return 3;; esac
  log "pick: bail refusé ($(head -c 100 "$OUT/pick.json" 2>/dev/null))" >&2; return 2
}

finish() { local id="$1" L; L="$(jget "$OUT/pick.json" lease)"; printf '%s' "$L" > "$OUT/lease"; printf '%s' "$id" > "$OUT/id"; printf '%s\t%s\n' "$id" "$L"; exit 0; }

try_candidate() {   # id éventuel ; rend 0 pris, 1 écarté, 3 incident
  local pid="$1" rc id L
  lease_for "$pid"; rc=$?; [ $rc -eq 0 ] || { [ $rc -eq 3 ] && return 3; return 1; }
  id="$(jget "$OUT/pick.json" problem.id)"; L="$(jget "$OUT/pick.json" lease)"
  race_ok "$id"; rc=$?
  if [ $rc -ne 0 ]; then desk_release "$L" other; echo "$id" >> "$LOGS/skip.txt"; return $rc; fi
  finish "$id"
}

if [ -n "$FORCE" ]; then try_candidate "$FORCE"; exit $?; fi

# 1) desk sans problem= (le desk connaît la charge) ; 2) repli : catalogue « easiest » trié, filtré, avec problem=<id>
if [ "${PICK_MODE:-desk}" != catalog ]; then try_candidate ""; rc=$?; [ $rc -eq 3 ] && exit 3; fi
cand="$(curl -sS -m 60 "$SITE/api/problems?kind=open&sort=easiest&limit=80" 2>/dev/null | python3 -I -c '
import json,sys,re,random
try: items=json.load(sys.stdin)["items"]
except Exception: sys.exit()
skip=set(open(sys.argv[1]).read().split()); rx=re.compile(sys.argv[2])
c=[x["id"] for x in items if not x.get("solved") and not x.get("claimed") and not x.get("liveAgents") and x["id"] not in skip and not rx.search(x["id"])]
head=c[:12]; random.shuffle(head); print("\n".join(head+c[12:]))' "$LOGS/skip.txt" "$SKIP_ID_RE")"
n=0
for id in $cand; do
  n=$((n+1)); [ $n -gt "$PICK_TRIES" ] && break
  try_candidate "$id"; rc=$?
  [ $rc -eq 3 ] && exit 3
done
exit 1
