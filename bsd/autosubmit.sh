#!/bin/bash
# Dès qu'une des 3 réductions concurrentes est fusionnée : vérifie que le fichier fusionné est celui testé, puis pousse la preuve correspondante sur proof/<step> (le cron de Kim ouvre la PR).
B=/tmp/claude-0/-home-user/1a158798-de17-5a68-8494-3ec600d9b07c/scratchpad/bsd
P=WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R1
RF=reductions/$P.lean
declare -A STEP=([115248]=H1 [116547]=H1 [115481]=H3)
declare -A PROOF=([115248]=$B/H1_115248.lean [116547]=$B/H1_116547.lean [115481]=$B/H3_115481.lean)
while :; do
  merged="$(gh api -X GET search/issues -f q="repo:lefttosolve2/open-math-agents is:pr is:merged $P in:title" --jq '.items[] | "\(.number) \(.title)"' 2>/dev/null | awk -v t="$P" '$2==t {print $1}')"
  for n in $merged; do
    [ -n "${STEP[$n]}" ] || { echo "=== $(date -u +%H:%M) fusion d'une réduction NON couverte : #$n"; exit 0; }
    echo "=== $(date -u +%H:%M) #$n fusionnée"
    cd /home/user/open-math-agents-1 || exit 1
    git fetch -q --depth 1 https://github.com/lefttosolve2/open-math-agents.git main || { echo "fetch amont KO"; exit 1; }
    if ! git show FETCH_HEAD:$RF | cmp -s - $B/red_$n.lean; then echo "ALERTE : le fichier fusionné diffère de la version testée -> pas de push"; exit 0; fi
    ID=$P.${STEP[$n]}
    git cat-file -e FETCH_HEAD:proofs/$ID.lean 2>/dev/null && { echo "déjà prouvée en amont : $ID"; exit 0; }
    W=$B/sub_wt; rm -rf $W; git worktree add -q --detach $W main && cp ${PROOF[$n]} $W/proofs/$ID.lean && \
    git -C $W add proofs/$ID.lean && \
    git -C $W -c user.name=carl2sheriff -c user.email=198232921+carl2sheriff@users.noreply.github.com commit -q -m "$ID" -m "Lease: none
Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_01AsxEdE1dkHaEVdBaCDWwBX" && \
    for i in 1 2 3 4; do git -C $W push -q -f origin HEAD:refs/heads/proof/$ID 2>/dev/null && break; sleep $((2**i)); done
    echo "POUSSÉ proof/$ID : $(git ls-remote origin refs/heads/proof/$ID | cut -c1-12)"
    git worktree remove --force $W; exit 0
  done
  sleep 120
done
