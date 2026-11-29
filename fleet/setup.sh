#!/bin/bash
# setup.sh : prérequis, clone du fork + remote amont, formal-conjectures + cache Mathlib, test de bout en bout de check.sh.
# Idempotent : on peut le relancer. Variables : FLEET_HOME (défaut ~/oma-fleet), SETUP_TEST_ID (preuve fusionnée de test),
# SETUP_NO_GH=1 (saute la vérification gh : tests uniquement).
. "$(cd "$(dirname "$0")" && pwd)/lib.sh"
SETUP_TEST_ID="${SETUP_TEST_ID:-mo-491365}"
step() { echo; echo "== $*"; }
fail() { echo "ECHEC : $*" >&2; exit 1; }

step "1/5 prérequis"
for c in git curl python3 perl; do need "$c" || fail "installer $c"; done
if ! command -v lake >/dev/null 2>&1; then
  echo "elan absent : installation (toolchain Lean choisie ensuite par le dépôt)"
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none || fail "installation d'elan"
  export PATH="$HOME/.elan/bin:$PATH"
fi
need lake || fail "lake introuvable après elan"
need gh || fail "installer la CLI gh (https://cli.github.com) puis : gh auth login"
if [ "${SETUP_NO_GH:-0}" != 1 ]; then
  gh auth status >/dev/null 2>&1 || fail "gh non authentifié : gh auth login (compte $HANDLE)"
  who="$(gh api user --jq .login 2>/dev/null)"
  [ "$who" = "$HANDLE" ] || echo "ATTENTION : gh est connecté en '$who', les PR seront au nom de ce compte (HANDLE attendu : $HANDLE)"
  gh auth setup-git >/dev/null 2>&1 || true
fi
if command -v claude >/dev/null 2>&1; then echo "claude : $(claude --version 2>&1 | head -1)"
else fail "CLI claude absente : npm install -g @anthropic-ai/claude-code puis lancer 'claude' une fois pour se connecter"; fi
command -v flock >/dev/null 2>&1 && echo "verrous : flock" || echo "verrous : repli mkdir (pas de flock, normal sur macOS)"
echo "cœurs : $(ncores)   MAX_LEAN : $MAX_LEAN   mémoire libre : $(mem_avail_mb) Mo"

step "2/5 dépôt (fork $FORK_REPO + remote upstream)"
if [ ! -d "$REPO/.git" ]; then
  if [ "${SETUP_NO_GH:-0}" = 1 ]; then fail "$REPO absent"; fi
  gh repo clone "$FORK_REPO" "$REPO" || fail "clone du fork"
fi
git -C "$REPO" remote get-url upstream >/dev/null 2>&1 || git -C "$REPO" remote add upstream "https://github.com/$UPSTREAM_REPO"
up_fetch || fail "fetch upstream"
WANT="$(git -C "$REPO" show upstream/main:data/catalog.json | python3 -I -c 'import json,sys;print(json.load(sys.stdin)["meta"]["upstreamCommit"])')"
echo "formal-conjectures attendu : $WANT"

step "3/5 formal-conjectures + cache Mathlib"
if [ ! -d "$OMA_FC/.git" ] && [ ! -f "$OMA_FC/lakefile.toml" ]; then
  git clone --filter=blob:none https://github.com/google-deepmind/formal-conjectures "$OMA_FC" || fail "clone formal-conjectures"
fi
if [ -d "$OMA_FC/.git" ]; then
  [ "$(git -C "$OMA_FC" rev-parse HEAD)" = "$WANT" ] || { git -C "$OMA_FC" fetch --depth 1 origin "$WANT" 2>/dev/null || git -C "$OMA_FC" fetch origin; git -C "$OMA_FC" checkout -q "$WANT" || fail "checkout $WANT"; }
fi
(cd "$OMA_FC" && lake exe cache get) || fail "lake exe cache get (réseau ? espace disque : compter ~10 Go)"

step "4/5 worktree d'essai + check.sh sur une preuve déjà fusionnée ($SETUP_TEST_ID)"
T="$WORK/setup-test"; git -C "$REPO" worktree prune
[ -e "$T/.git" ] || git -C "$REPO" worktree add -q --detach "$T" upstream/main || fail "worktree"
git -C "$T" checkout -q -f --detach upstream/main
[ -f "$T/proofs/$SETUP_TEST_ID.lean" ] || fail "proofs/$SETUP_TEST_ID.lean absent en amont : SETUP_TEST_ID=<id fusionné>"
t0=$(date +%s)
( cd "$T" && PATH="$KIT/bin:$PATH" OMA_FC="$OMA_FC" tools/check.sh "proofs/$SETUP_TEST_ID.lean" "$LOGS/setup-verdict.json" > "$LOGS/setup-check.out" 2>&1 )
v="$(jget "$LOGS/setup-verdict.json" verdict)"
echo "verdict : ${v:-aucun} en $(( $(date +%s) - t0 )) s ($(jget "$LOGS/setup-verdict.json" reason))"
[ "$v" = accepted ] || fail "check.sh n'accepte pas une preuve fusionnée : voir $LOGS/setup-check.out et $LOGS/setup-verdict.json"

step "5/5 desk"
code="$(curl -sS -m 30 -o /dev/null -w '%{http_code}' "$SITE/api/pending?handle=$HANDLE")"; echo "API site : HTTP $code"
echo; echo "OK. Essai à blanc : DRY=1 $KIT/fleet.sh start 1   puis   $KIT/fleet.sh stop"
echo "Réel : $KIT/fleet.sh start 3"
