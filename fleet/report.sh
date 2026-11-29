#!/bin/bash
# report.sh [heures=24] : tentatives, acceptées, taux, points (via /api/pending)
. "$(cd "$(dirname "$0")" && pwd)/lib.sh"
H="${1:-24}"
python3 -I - "$ATTEMPTS" "$H" <<'PY'
import json,sys,time,datetime,collections
f,h=sys.argv[1],float(sys.argv[2]); lim=time.time()-h*3600
c=collections.Counter(); cost=0.0; secs=0; n=0
try: lines=open(f).read().splitlines()
except FileNotFoundError: lines=[]
for l in lines:
    try: d=json.loads(l)
    except Exception: continue
    try: t=datetime.datetime.strptime(d["ts"],"%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=datetime.timezone.utc).timestamp()
    except Exception: continue
    if t<lim: continue
    n+=1; c[d.get("verdict")]+=1; cost+=d.get("cost_usd") or 0; secs+=d.get("secs") or 0
ok=c["submitted"]+c["dry_accepted"]
print("Tentatives (%dh) : %d   soumises/acceptées localement : %d   taux : %s" % (h,n,ok,"%.0f%%"%(100*ok/n) if n else "-"))
print("  par verdict : "+(", ".join("%s=%d"%kv for kv in c.most_common()) or "-"))
print("  coût déclaré par claude : $%.2f   temps cumulé : %.1f h" % (cost,secs/3600))
PY
curl -sS -m 30 "$SITE/api/pending?handle=$HANDLE" 2>/dev/null | python3 -I -c '
import json,sys,collections
try: d=json.load(sys.stdin)
except Exception: print("  /api/pending indisponible"); sys.exit()
s=d.get("submissions") or []; c=collections.Counter(x.get("state") for x in s)
pts=sum((x.get("points") or 0) for x in s if isinstance(x.get("points"),(int,float)))
print("Site (%s) : %d soumissions listées : %s" % (d.get("handle"),len(s),", ".join("%s=%d"%kv for kv in c.most_common())))
for k in ("points","totalPoints","score"):
    if k in d: print("  %s : %s" % (k,d[k]))
if pts: print("  points (somme des soumissions listées) : %s" % pts)
q=d.get("queue") or {}
if q: print("  file du vérificateur : %s en cours, %s en attente, %s verdicts/h" % (q.get("running"),q.get("queued"),q.get("perHour")))'
