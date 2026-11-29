# Kit flotte : N agents Claude Code (`claude -p`) 24 h/24 sur lefttosolve.com

Chaque worker boucle : prend un problème ouvert (desk, bail), écrit une preuve Lean avec `claude -p`, la vérifie avec `tools/check.sh` du dépôt amont, puis ouvre la PR (compte carl2sheriff) et relâche le bail. Un seul dossier de travail : `~/oma-fleet` (variable `FLEET_HOME`). Mac ou Linux, bash 3.2+ suffit.

## Installation en 5 commandes

```sh
# 0. prérequis à faire une fois à la main : gh auth login (compte carl2sheriff) ; npm i -g @anthropic-ai/claude-code puis lancer `claude` une fois pour se connecter
cp -r fleet ~/oma-fleet-kit && cd ~/oma-fleet-kit        # le dossier de ce kit
./setup.sh                                               # 1. elan, clone du fork + remote amont, formal-conjectures, cache Mathlib, test check.sh (10 à 40 min, ~10 Go)
DRY=1 ./fleet.sh start 1                                 # 2. essai à blanc : tout jusqu'à check.sh, sans push ni PR (bail relâché « other »)
./report.sh 1                                            # 3. voir la tentative ; puis ./fleet.sh stop
./fleet.sh start 3                                       # 4. vrai lancement (3 workers pour commencer)
./fleet.sh status                                        # 5. suivi ; ./report.sh pour les points
```
Reboot ou fermeture de session : relancer `./fleet.sh start N` (sous Linux/Mac, `nohup` suffit ; pour survivre à la fermeture du terminal sans surveillance, lancer dans `tmux`/`screen`). Mac : empêcher la veille avec `caffeinate -dimsu &`.

## Réglages (variables d'environnement, ou fichier `~/oma-fleet/fleet.env` lu à chaque lancement)

| Variable | Défaut | Rôle |
|---|---|---|
| `N` (argument de `start`) | - | nombre de workers ; commencer à 3, monter si le quota et les cœurs suivent |
| `MAX_LEAN` | cœurs / 2 | compilations Lean simultanées (sémaphore sur `lake` et `lean`, y compris celles de claude) |
| `MIN_FREE_MB` | 3000 | une compilation n'attend un créneau que s'il reste cette mémoire libre |
| `MODEL` | `sonnet` | `MODEL=opus ./fleet.sh start 2` pour Opus (beaucoup plus de quota par tentative) |
| `ATTEMPT_TIMEOUT` | 1800 | secondes de `claude -p` par tentative |
| `MAX_TURNS` | 60 | tours max par tentative (ignoré si la CLI n'a pas `--max-turns`) |
| `MAX_BUDGET_USD` | vide | plafond $ par tentative (clé API seulement) |
| `SKIP_ID_RE` | `142` isolé | id à ne jamais prendre (campagne collective Erdős 142) |
| `RETRY_DAYS_FAIL` | 1 | jours avant de reprendre un problème qui a échoué |
| `PICK_MODE` | desk | `catalog` = viser d’abord les problèmes les plus faciles du catalogue (le desk redonne souvent des étapes difficiles) |
| `DRY` | 0 | 1 = pas de push, pas de PR |

Règle pratique mémoire : un check Lean prend 2 à 8 Go. 16 Go : MAX_LEAN=2 ; 32 Go : 4.

## Coûts et limites à surveiller
- Chaque worker consomme le quota de l'abonnement Claude de Kim en continu : N=3 en Sonnet peut déjà user une limite 5 h d'un forfait Pro/Max 5x en quelques heures. Si la CLI répond « limit reached », les tentatives échouent vite (verdict `no_proof`, 0 tour) : surveiller `./report.sh` ; un taux d'échec soudain ≈ quota épuisé. Faire `./fleet.sh stop now` et attendre la fenêtre suivante, ou passer en clé API (`ANTHROPIC_API_KEY`, facturation au jeton ; fixer `MAX_BUDGET_USD`).
- Le coût déclaré par `claude` est dans `logs/attempts.jsonl` (`cost_usd`) et résumé par `report.sh`.
- Le desk plafonne les baux ouverts par compte (réponse `too_many_leases` : le worker patiente 1 min et réessaie) ; plafond non mesuré, rester à N ≤ 8 au début.
- File du vérificateur côté site : plusieurs centaines de PR en attente (`report.sh` l'affiche) ; le crédit arrive donc avec 15 à 60 min de retard.
- Disque : ~10 Go pour formal-conjectures + 0,5 Go par worker.

## Arrêt
- Doux : `./fleet.sh stop` (pose `~/oma-fleet/STOP`, chaque worker finit sa tentative, 30 min max + check).
- D'urgence : `./fleet.sh stop now` (TERM aux workers et à leurs enfants ; baux relâchés « other »). En dernier recours : `touch ~/oma-fleet/STOP; pkill -f oma-fleet-kit/worker.sh; pkill -f 'claude -p'`.
- Repartir : `./fleet.sh start N` (efface STOP).

## Fichiers
`setup.sh`, `pick.sh` (choix + course), `worker.sh <slot>`, `fleet.sh start|stop|status`, `report.sh`, `PROMPT-worker.md` (règles de soumission, à adapter si les règles du lint changent), `lib.sh` (réglages, sémaphore), `bin/` (enveloppes `lake`/`lean`). Journaux : `~/oma-fleet/logs/worker-<n>.log`, `attempts.jsonl` (id, slot, secs, verdict, pr, cost_usd), `run/slot<n>/` (prompt, sortie claude, verdict du check, dernière tentative).

## Garde-fous intégrés
Aucune PR si : preuve déjà dans `upstream/main`, PR ouverte au même titre (re-contrôlé juste avant le push), problème déjà résolu sur le site, `check.sh` pas `accepted`. Bail avec battement toutes les 5 min ; s'il est « settled » (résolu ailleurs), claude est arrêté. Claude n'a ni `git push` ni `gh` : seul le script soumet. Commit signé `carl2sheriff <198232921+carl2sheriff@users.noreply.github.com>` avec `Lease: <L>`.

## Authentification (travaux sans surveillance)

Un login interactif (`claude auth login`) expire et ne se renouvelle pas en tâche de fond. Pour la flotte :
1. Sur une machine avec navigateur, le titulaire de l'abonnement lance `claude setup-token` (jeton longue durée).
2. Sur la machine de la flotte, il crée lui-même le fichier, sans passer par un chat, un Slack ou un log :
   `umask 077; printf 'CLAUDE_CODE_OAUTH_TOKEN=%s\n' '<jeton>' > "$FLEET_HOME/claude.env"; chmod 600 "$FLEET_HOME/claude.env"`
3. `./fleet.sh start N` charge ce fichier, teste une réponse de claude et refuse de démarrer si l'authentification échoue.
4. À la première erreur d'authentification en cours de route, toute la flotte s'arrête (fichiers STOP et STOP_AUTH) au lieu de brûler des baux.
