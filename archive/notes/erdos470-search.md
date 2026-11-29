# Erdős 470 (i) : recherche d'un nombre bizarre impair au format de R2.H2

Date : 2026-11-28. Code et journaux : `prizes/470/`. Résultat : **aucun candidat**.

## 1. Témoin exigé (lu dans `reductions/Erdos470.erdos_470.parts.i.R2.lean`, FETCH_HEAD)

`H2 : ∃ m t E, Odd m ∧ Odd t ∧ Coprime m t ∧ 0 < E ∧ σ(m)·σ(t) = 2·m·t + E ∧ (∀ p ∈ t.primeFactors, E < p) ∧ (∀ s ⊆ m.divisors, Σ s ≠ E)`.
D'après H1, tout témoin donne n = m·t bizarre impair. H2 revient donc à trouver un bizarre impair de cette forme : la réduction n'offre aucun raccourci.
Avec t = 1, la condition sur les premiers est vide et H2 revient exactement à « m est bizarre impair ».

## 2. Espace déjà exclu par la littérature

- Fang, arXiv:2207.12906, Thm 1.1 : aucun bizarre impair < 10^21. Thm 1.2 : aucun < 10^28 d'abondance σ(n) − 2n < 10^14.
  Coût : 80 + 150 années-cœur (yoyo@home, 2013-2015). Méthode : parcours en profondeur de l'arbre « ajouter un premier ≥ le plus grand », élagage par la Prop. 3.3.
  Prop. 3.1 : le plus petit bizarre impair est un abondant primitif.
- Hearn (2005) : < 10^17.
- « Au moins 6 facteurs premiers distincts » : **non vérifié**. L'affirmation n'est pas dans Fang ; Melfi et AHMP19 évoquent une borne sur ω, mais je n'ai pas confirmé sa valeur.
- Lemme du brief (vérifié) : tout n impair avec σ(n) = 2n + 2 est bizarre, car 2 n'est pas somme de diviseurs impairs distincts. Fang (Thm 1.2) exclut ces n jusqu'à 10^28.

## 3. Méthode (résolution exacte, pas d'énumération de n)

Pour chaque m impair, on pose s = σ(m) et D = 2m − s.
- Il faut D > 0. Si m est abondant et t > 1, alors E ≥ t + σ(m) > p, ce qui est impossible.
- Lacunes de m : valeurs E qui ne sont pas somme de diviseurs distincts de m. On les calcule exactement par programmation dynamique (bitset) jusqu'à E_max = 2s/D + 2 (car E < p ≤ (s + √N)/D).
  Quand D est minuscule : lemme de chaîne d'intervalles, ou DP exacte de repli (312 cas).
- t = p : p = (s − E)/D.
- t = p² : D·p² − s·p − (s − E) = 0.
- t = pq : (Dp − s)(Dq − s) = N := s² + D(s − E). On énumère **tous** les diviseurs u ≤ √N avec u ≡ −s (mod D), par boucle directe ou par factorisation complète de N. Les cas longs sont repris en Python/sympy (`defer.py`).
- t = rpq (r < p < q) : cœur m·r, avec s' = s(r+1), D' = rD − s > 0, r ∈ (s/D, r_max], E < r. Restreint aux m vérifiant s/D ≤ 1000.
- Primalité : Miller-Rabin à 13 bases (déterministe < 3,3·10^24 ; Miller-Rabin ne rejette jamais un premier, donc aucun témoin ne peut être manqué).

**Validation.** Un mode debug autorise les m pairs (même code).
- Il retrouve exactement les 9 bizarres pairs ≤ 20 000 qui ont cette structure (70, 836, 4030, 5830, 7192, 7912, 9272, 10792, 17272), à l'identique de la liste brute calculée indépendamment.
- Les 891 sorties du debug (m ≤ 20 000, n de toute taille) sont toutes certifiées bizarres par `verify.py` (sympy : factorisation, σ exact, DP exacte).
- Mode t = rpq : il retrouve exactement les 5 bizarres pairs ≤ 300 000 qui ont 3 premiers simples > E.

## 4. Espace fouillé (n de toute taille dans chaque famille)

| étape | famille | m impair | (m,E) résolus | solutions entières | témoins |
|---|---|---|---|---|---|
| 1 | t ∈ {p, p², pq} | ≤ 2,1·10^9 (1,05·10^9 m déficients) | 1,47·10^9 | 43 | 0 |
| 2 | t ∈ {p, p², pq} | (2,1·10^9, 10^11] (4,87·10^10 m déficients) | 6,87·10^10 (dont 6 197 repris par sympy) | 6 | 0 |
| 2b | t ∈ {p, p², pq} | (10^11, 2·10^11] (4,98·10^10 m déficients) | 7,02·10^10 (dont 6 296 repris par sympy) | 1 | 0 |
| 3 | t = rpq, s/D ≤ 1000 | ≤ 2·10^9 (9,96·10^8 m déficients ; 63 681 m exclus car s/D > 1000) | 1,36·10^9 (dont 269 939 repris par sympy) | 3 | 0 |
| 4 | t ∈ {p, p², pq} | (2·10^11, 10^12] (3,98·10^11 m déficients) | 5,62·10^11 (dont 44 771 repris par sympy ; 11 m à abondance > 2^31 refermés par DP exacte sans plafond, 13 cas sympy) | 6 | 0 |

- « Solutions entières » : p et q entiers vérifiant l'équation, avec p > E. 11 d'entre elles ont p et q premiers, mais p | m ou q | m. Ce ne sont pas des témoins (t n'est pas premier avec m).
- Aucune lacune « non résolue » ne reste ; tous les cas différés ont été traités.

**Ce qui est nouveau par rapport à Fang.** Dans ces familles, E ≤ 2s/D + 2 < 10^14 toujours. Les membres avec n < 10^28 étaient donc déjà exclus. L'apport porte uniquement sur les membres n ≥ 10^28, qui existent en grand nombre : q peut atteindre N/D, soit environ 4m², donc n peut aller jusqu'à environ m^4.
Énoncé couvert : il n'existe aucun bizarre impair n = m·t au format R2.H2 avec t ∈ {p, p², pq} et m ≤ 10^12, ni avec t = rpq, m ≤ 2·10^9 et σ(m)/(2m − σ(m)) ≤ 1000. Calcul total : environ 3 h 40 sur 4 cœurs (étape 4 : 2 h 20, reprise après un redémarrage du conteneur).

## 5. Conclusion

Aucun candidat. Chaque témoin de R2.H2 est un bizarre impair, et l'espace naturel (abondance faible) est déjà exclu jusqu'à 10^28. Ce que nous ajoutons est une tranche structurée au-delà, sans signal.
Recommandation : **arrêter**. L'extension à m ≤ 10^12 (2026-11-29) n'a rien donné ; t à 4 premiers ou m plus grand n'a pas d'espérance raisonnable de succès.

Fichiers : `470/oddweird.c` (recherche C + OpenMP), `470/verify.py` (vérificateur indépendant), `470/defer.py` (cas différés, sympy), `470/s*.ck` (checkpoints et statistiques par tranche), `470/s*.log`, `470/s*.hits*`, `470/lit/fang.txt`.
