#!/bin/bash
# fleet.sh start N | stop [now] | status
. "$(cd "$(dirname "$0")" && pwd)/lib.sh"
cmd="${1:-status}"
alive() { local p; p="$(cat "$RUN/worker$1.pid" 2>/dev/null)"; [ -n "$p" ] && kill -0 "$p" 2>/dev/null; }
kill_tree() { local c; for c in $(pgrep -P "$1" 2>/dev/null); do kill_tree "$c"; done; kill "$1" 2>/dev/null; }
case "$cmd" in
start)
  N="${2:?usage: fleet.sh start N}"; case "$N" in ''|*[!0-9]*) echo "N doit être un entier"; exit 1;; esac
  [ "$N" -ge 1 ] && [ "$N" -le 32 ] || { echo "N entre 1 et 32"; exit 1; }
  need git && need gh && need curl && need python3 && need claude && need lake || exit 1
  [ -d "$REPO/.git" ] && [ -d "$OMA_FC" ] || { echo "dépôt ou formal-conjectures absent : lancer setup.sh d'abord"; exit 1; }
  if [ "${DRY:-0}" != 1 ] || [ "${PREFLIGHT:-1}" = 1 ]; then
    pf="$(claude -p 'Reply with the single word OK.' --model "$MODEL" --output-format json 2>&1)"
    if printf '%s' "$pf" | grep -Eq "$AUTH_ERR_RE" || ! printf '%s' "$pf" | grep -q '"is_error": *false'; then
      echo "refus de démarrer : claude ne répond pas (authentification ?)"; printf '%s\n' "$pf" | head -c 300; echo
      echo "=> claude setup-token, puis jeton dans $CLAUDE_ENV_FILE (chmod 600). Voir README-fleet.md."
      exit 1
    fi
  fi
  rm -f "$STOP_FILE" "$STOP_AUTH_FILE"; : > "$LOGS/skip.txt"
  echo "flotte : $N workers, modèle $MODEL, MAX_LEAN=$MAX_LEAN, délai ${ATTEMPT_TIMEOUT}s, DRY=${DRY:-0}"
  for i in $(seq 1 "$N"); do
    if alive "$i"; then echo "worker $i déjà actif"; continue; fi
    nohup "$KIT/worker.sh" "$i" >> "$LOGS/worker-$i.log" 2>&1 < /dev/null &
    echo $! > "$RUN/worker$i.pid"; sleep 2
  done
  echo "journaux : $LOGS/worker-<n>.log   arrêt : fleet.sh stop" ;;
stop)
  touch "$STOP_FILE"
  if [ "${2:-}" = now ]; then
    for f in "$RUN"/worker*.pid; do [ -e "$f" ] || continue; p="$(cat "$f")"
      if kill -0 "$p" 2>/dev/null; then kill -TERM "$p" 2>/dev/null; pkill -TERM -P "$p" 2>/dev/null; fi; done
    sleep 3; echo "arrêt immédiat envoyé (les baux sont relâchés « other »)"
  else
    echo "STOP posé : chaque worker termine sa tentative en cours (jusqu'à ~$((ATTEMPT_TIMEOUT/60)) min + check) puis s'arrête. Plus vite : fleet.sh stop now"
  fi ;;
status)
  n=0; for f in "$RUN"/worker*.pid; do [ -e "$f" ] || continue; i="${f##*worker}"; i="${i%.pid}"
    if alive "$i"; then n=$((n+1)); else rm -f "$f"; fi; done
  echo "workers actifs : $n   STOP : $([ -e "$STOP_FILE" ] && echo oui || echo non)   compilations Lean : $(slots_in_use)/$MAX_LEAN   mémoire libre : $(mem_avail_mb) Mo"
  [ -f "$ATTEMPTS" ] && { echo "dernières tentatives :"; tail -n 5 "$ATTEMPTS" | python3 -I -c '
import json,sys
for l in sys.stdin:
    try: d=json.loads(l)
    except Exception: continue
    print("  %s slot%s %-8s %4ss %s %s" % (d.get("ts","")[11:19], d.get("slot"), d.get("verdict"), d.get("secs"), d.get("id","")[:60], d.get("pr") or ""))'; } ;;
*) echo "usage: fleet.sh start N | stop [now] | status"; exit 1 ;;
esac
