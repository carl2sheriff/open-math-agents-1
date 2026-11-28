# Erdős 197 — journal de recherche (2026-11-28)

**Verdict : PARTIEL.** Ni preuve ni réfutation. Ce journal donne : la définition exacte, des reformulations prouvées,
un théorème d'impossibilité prouvé pour toute une famille de constructions (composantes finies / type Geneson),
un lemme de rapport prouvé pour les constructions par blocs-intervalles, et des indices SAT solides montrant que
**toute construction par blocs-intervalles alternés échoue** (dyadique et variantes). Rien n'a été soumis ni formalisé.

Scripts (Python + pysat/CaDiCaL) : `/tmp/claude-0/-home-user/1a158798-de17-5a68-8494-3ec600d9b07c/scratchpad/e197/code/`.

---

## 1. Énoncé exact (Lean)

`FormalConjectures/ErdosProblems/197.lean` :
`∃ A B : Set ℕ, IsCompl A B ∧ (∃ f : ℕ ≃ A, ¬HasMonotoneAP (Subtype.val ∘ f) 3) ∧ (∃ g : ℕ ≃ B, ¬HasMonotoneAP (Subtype.val ∘ g) 3)`.

`HasMonotoneAP f k := ∃ l : List β, (l.map f).IsAPOfLength k ∧ l.Pairwise (· < ·)` (FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean:246),
avec `List.IsAPOfLengthWith s l a d := s = (range l).map (a + n•d) ∨ s = (range l).reverse.map (a + n•d)`.
Donc : indices `i < j < k` **quelconques** (pas consécutifs), valeurs en PA **croissante ou décroissante**, `d : ℕ`.
`d = 0` est exclu de fait (val ∘ f injective, indices distincts).

**Lemme L0 (à formaliser en premier).** Pour `h : ℕ → ℕ` injective,
`¬HasMonotoneAP h 3 ↔ ∀ i j k, i < j → j < k → h i + h k ≠ 2 * h j`.
(⇐ : une PA monotone donne `h i + h k = 2 h j`. ⇒ : si `h i + h k = 2 h j` avec valeurs distinctes, la liste `[i,j,k]`
est une PA croissante si `h i < h j`, décroissante sinon.) `ℕ ≃ A` impose A, B infinis.

## 2. Littérature et statut

- erdosproblems.com/197 : **ouvert** ; « avec trois ensembles c'est possible ». [ErGr79], [ErGr80].
- DEGS 1977 (Davis–Entringer–Graham–Simmons) : toute ω-permutation de ℕ contient une 3-PA monotone ; il existe des
  permutations sans 5-PA monotone. Erdős 196 (4-PA) est **résolu négativement** : Ho 2026, puis Kruer–Kohlmeyer
  (preuve Lean citée dans `196.lean`).
- LeSaulnier–Vijay : α_ℕ(3) ≥ 1/2, β_ℕ(3) ≥ 1/4 (densités sup/inf maximales d'un ensemble 3-permutable).
- Geneson, arXiv:2608.12604 (août 2026) : α_ℕ(3) ≥ 2/3 ; construction = blocs finis `B_k = ∪_j [L_k 4^j + M_{k-1}, 2L_k 4^j]`
  ordonnés par l'ordre binaire d'Ardal–Brown–Jungić (ABJ), **sans aucune 3-PA à cheval sur deux blocs**.
- Forum erdosproblems (wkasel, 26/08/2026, non vérifié) : la partition dyadique `S_A = ∪_{k pair}(2^{k-1},2^k]` n'est pas
  3-permutable (aucun ordre ω) ; noyau de 3 axiomes `{2M−5≺M+5, 2M−3≺M+6, 2M−10≺M+3}` (valeurs 15, 16) incompatible avec
  l'absence de PA pour M ≡ 0 mod 8. Code : github.com/Wkasel/erdos197. La densité ne tranche rien (α_ℕ(3) ≥ 2/3 > 1/2).

## 3. Reformulations et lemmes prouvés

Notation : S ⊆ ℕ infini, σ = s_0, s_1, … une énumération (ordre ω), P_n = {s_0,…,s_{n−1}}, Pred(y) = prédécesseurs de y.

**R1 (critère du milieu).** σ est sans 3-PA monotone ⇔ pour tout n et tout x ∈ P_n : `2 s_n − x ∈ S ⇒ 2 s_n − x ∈ P_n`.
Autrement dit s_n n'est jamais le milieu d'un couple (placé, non placé) ; équivalemment Pred(y) est stable par la
réflexion autour de y (dans S). *Preuve :* une PA monotone en positions i<j<k a son terme médian en position j ; c'est
exactement x = s_i ∈ P_j, y = s_j, z = 2y − x = s_k ∉ P_j. Réciproque identique.
Conséquence : la seule contrainte est « chaque y arrive après le reflet de tous ses prédécesseurs ».

**R2.** La 3-permutabilité est héréditaire (restreindre σ à un sous-ensemble infini), invariante par x ↦ ax+b (a>0).
Un ensemble permutable ne contient **aucune PA infinie** (restriction = copie affine de ℕ, puis DEGS).

**R3 (DEGS en une ligne).** Si y est un record (plus grand que tous ses prédécesseurs) alors `(2y − Pred(y)) ∩ S = ∅`.
Pour ℕ : le premier élément a et le premier élément ultérieur b > a donnent 2b − a ∈ ℕ placé après b.

**R4 (suffisant, composantes finies).** Si l'hypergraphe des 3-PA contenues dans S a toutes ses composantes connexes
finies, S est 3-permutable (énumérer les composantes une à une, ordre ABJ dans chacune). C'est le mécanisme de Geneson.

**R5 (lemme de chaîne).** Si F est un segment initial de σ, il n'existe pas de suite infinie y_0, y_1, … dans S∖F avec
y_{i+1} = 2y_i − x_i, x_i ∈ F (chaque y_{i+1} doit précéder y_i par R1 ⇒ Pred(y_0) infini).

**Théorème W (prouvé) — pas de construction « sans regard en avant » à deux couleurs.**
Soit ℕ = A ⊔ B sans PA infinie dans A ni dans B, et x_A ∈ A, x_B ∈ B de même parité, δ = (x_B − x_A)/2.
Alors il existe une infinité de y tels que (x, y, 2y − x) soit monochromatique pour un x ∈ {x_A, x_B}.
*Preuve :* sinon, pour y grand, posons t = 2y − x_A = 2(y+δ) − x_B. Si c(y)=A et c(y+δ)=B, alors c(t) ≠ A (paire x_A, y)
et c(t) ≠ B (paire x_B, y+δ) : absurde. Donc c(y)=A ⇒ c(y+δ)=A pour y grand : PA infinie dans A si δ>0, dans B si δ<0
(contraposée). Une telle paire existe toujours : sinon tous les impairs sont d'une couleur et tous les pairs d'une couleur, et une
classe contient une PA infinie. ∎
*Conséquences :* (i) aucune 2-coloration de ℕ n'a toutes ses composantes de 3-PA monochromatiques finies — R4/Geneson
ne peut pas servir pour les deux parts ; (ii) dans tout témoin OUI, l'une des parts doit placer infiniment souvent un
élément 2y − x > y **avant** y (x précoce) : l'ordre doit « regarder en avant ».

**Lemme B (prouvé) — rapport des blocs-intervalles.** Supposons ℕ découpé en intervalles consécutifs I_k = (t_{k−1}, t_k]
de couleurs alternées, chaque classe ordonnée bloc par bloc dans l'ordre croissant des blocs (ordre interne libre),
|I_k| ≥ 2. Si les deux ordres sont sans 3-PA monotone, alors t_{k+1} ≥ 2t_k − x_0 − 1 pour tout k ≥ 3, où x_0 = min de la
couleur de I_k. *Preuve :* pour y ∈ I_k, z = 2y − x_0 > y doit précéder y s'il est de même couleur, donc être dans I_k ;
tout z ≡ x_0 (mod 2) dans (t_k, 2t_k − x_0] est donc de l'autre couleur ; si t_{k+1}+2 ≤ 2t_k − x_0, le bloc suivant de même
couleur contiendrait un tel z. ∎ Tous les blocs ont donc un rapport ≥ 2 − o(1), et la partie basse de chaque bloc
(y ≤ t_{k−1} + x/2, x précoce) doit attendre la partie haute (2y − x) : c'est la « zone d'inondation » du forum.

**Problème de bloc (prouvé équivalent).** Pour de tels ordres, chaque bloc I de couleur C, avec E = éléments de C
antérieurs et L = éléments de C postérieurs, doit admettre un ordre sans PA tel que : `2y − w ∈ E ⇒ w ≺ y`,
`2y − w ∈ L ⇒ y ≺ w`, et (contrainte dure) aucun y ∈ I, x ∈ E avec 2y − x ∈ L. (Script `blockcsp.py`.)

**Schéma d'obstruction locale (prouvé valide).** Pour tout F fini ⊂ S et toute fenêtre finie W ⊂ S assez loin, l'ordre
induit sur W est sans PA et vérifie `z ≺ y` dès que `2y − z ∈ F`. Si, pour une coloration fixée de F, une famille infinie
de fenêtres disjointes rend ce problème infaisable pour A ou pour B, la réponse est NON. Les configurations
{αN + β} (α dyadiques fixés, |β| borné) ont une combinatoire indépendante de N (N grand, N ≡ 0 mod 2^j) : une seule
instance UNSAT donnerait une réfutation complète, vérifiable par certificat DRAT.

## 4. Expériences (SAT, CaDiCaL via pysat)

| modèle (script) | résultat |
|---|---|
| fenêtre locale, F=[1,12] avec ≥6 de chaque couleur, W=[N,4N] (`local2.py`) | **SAT** pour N=16..48 : pas d'obstruction mono-fenêtre à ces échelles |
| calibration préfixe sur ℕ seul (`glob.py one`) | progression plafonne à 8–9 : le modèle voit bien DEGS |
| étapes-intervalles communes aux deux couleurs (`stage.py`, `stage_dfs.py`) | octaves UNSAT dès M_1 ≥ 3 ; glouton bloqué à [1,3,9,27,55] |
| coupures-intervalles séparées A/B à chaque octave (`cuts.py`, modèle faible) | SAT jusqu'à N=128 (ne prouve rien) |
| partition dyadique, ordres par blocs (`blockcsp.py`) | échoue au bloc (16,32] (cohérent avec le forum) |
| DFS sur toutes les partitions en blocs-intervalles alternés (`block_dfs.py`, bornes ≤ 3×) | ~30 min : aucune ne dépasse 77 (non exhaustif) |
| **gadget de paire** : bloc (t, 2t−2], E={e,e+1} (`scanE*.py`) | e ∈ [t/4, t/2) : infaisable pour **tout** 25 ≤ t ≤ 48 ; e ∈ [t/5, t/2) : infaisable pour tout 43 ≤ t ≤ 48 |
| blocs de rapport ≥ 4,5, E = paire quelconque (`scanR.py`) | infaisable (t = 16, 20, 24 testés) |
| noyaux minimaux (`core.py`) | 3–4 axiomes suffisent, ex. t=64, E={16,17} : {119≺68, 122≺69, 125≺71} ; configurations minimales de 29–38 points (`minK.py`), concentrées près de t, 3t/2 et [7t/4, 2t] |

**Lecture.** Avec le Lemme B, le bloc I_k contient (t, 2t−2] (t = t_{k−1}) et E contient tout le bloc précédent de même
couleur, un intervalle finissant en t_{k−2} = t/r_{k−1}. Si r_{k−1} ≤ 5, E contient une paire dans [t/5, t/2) ⇒ gadget ;
si r_{k−1} > 5, c'est le bloc I_{k−1} lui-même (rapport > 4,5) qui est infaisable. D'où, **sous réserve du lemme de
gadget pour tout t grand (vérifié seulement pour t ≤ 48 et des cas de grand rapport)**, la conjecture :
**aucune partition en blocs-intervalles alternés, avec ordres par blocs croissants, n'est un témoin OUI.**
Cela couvre et généralise le résultat dyadique du forum (mais seulement pour les ordres par blocs).

## 5. Tentatives de construction (toutes échouées)

1. Blocs sans PA à cheval (type Geneson) pour A et B : impossible (Théorème W ; et les inégalités directes
   t_{k+1} ≥ 2t_k − 1 et t_{k+1} ≤ 2t_k − t_{k−1} se contredisent).
2. Profil auto-similaire (blocs (αλ^k, βλ^k], (βλ^k, αλ^{k+1}]) sans contrainte interne : exige 2α ≥ β(1+1/λ) et β ≥ 2α,
   contradiction.
3. Dyadique et blocs-intervalles à bornes libres : morts (section 4).
4. Ordre unique par « rang » r croissant (octaves) + 2-coloration de l'hypergraphe des PA « mauvaises » : la contrainte
   « x petit, y grand ⇒ (x,y,2y−x) non monochromatique » est exactement ce que le Théorème W interdit.

## 6. Prochaines étapes

1. **Prouver le lemme de gadget pour tout t** (bloc (t,2t−2], paire {e,e+1} ⊂ [t/5,t/2)), par extraction de noyaux SAT
   lisibles comme l'a fait wkasel, puis le cas des blocs de grand rapport ⇒ théorème « pas de témoin par blocs-intervalles ».
   C'est formalisable (L0 + R1 + Lemme B + gadget décidable par `decide`/certificat).
2. **Pour OUI** : les témoins doivent avoir des préfixes non-intervalles avec regard en avant (Théorème W). Piste :
   chercher une coloration 2-automatique et un ordre automatique (relation ≺ et « prédécesseurs finis » exprimables),
   puis tout vérifier dans Walnut (ordre total, finitude des prédécesseurs, absence de PA monotone par couleur).
3. **Pour NON** : il faut un argument multi-échelles (aucune obstruction à une seule fenêtre jusqu'à N=48). Piste :
   combiner R5 (chaînes y → 2y−x) avec le gadget, en suivant le premier bloc de chaque échelle qui contient un élément
   placé « en avance ».

---

## Manche 2 (environ 30 appels) — tentative de trancher

Scripts : `/tmp/claude-0/-home-user/1a158798-de17-5a68-8494-3ec600d9b07c/scratchpad/e197/code2/`.
**Principe de rigueur.** Pour un *ansatz* (forme imposée de la coloration et de l'ordre), un UNSAT sur [1,N] est une
preuve (modulo le solveur) qu'**aucun** témoin de cette forme n'existe : un témoin infini se restreindrait à [1,N] et
satisferait toutes les clauses (on n'y écrit que des PA dont les trois termes sont ≤ N). Un SAT, lui, ne prouve rien
(le haut de la fenêtre n'est pas contraint).

### A. Côté OUI : ansatz structurés

| ansatz (script) | résultat |
|---|---|
| clé d'ordre (⌊log₂n⌋ − d(n), ρ(n)), ρ = ordre 2-adique ABJ, d ∈ {0,1}, couleur et d libres (`freeabj.py`) | **UNSAT à N=128** ; idem avec ρ inversé, ρ mixte (ABJ pour A, inverse pour B), d propre à chaque couleur |
| même chose avec ordre interne décroissant | UNSAT à N=64 |
| même chose avec d ∈ {0,1,2} (`abjD.py`) | SAT à 256, **UNSAT à N=384** (884 469 clauses, 157 s) |
| même chose avec d ∈ {0,1,2,3} (`abjD.py`) | SAT à 256 et à 512 (3,3 M clauses, 434 s) ; N=1024 non lancé jusqu'au bout (trop gros en Python). La solution à 512 n'est pas auto-similaire : coloration par parité sur les octaves 5–6 et d dépendant de la parité, octave 4 entièrement B, sommet non contraint |
| automate MSD base 2 à K ≤ 6 états → (couleur, d), d ∈ {0,1}, ordre interne ABJ (`autom.py`) | UNSAT à N=64 pour K = 2, 3, 4, 6 |
| automate K ≤ 6 états, d ∈ {0,1,2}, ordre interne ABJ (`autom2.py`) | K = 2, 3, 4 : UNSAT à 64 ; K = 6 : SAT à 64 (compteur de longueur trivial), **UNSAT à 128** |
| étages d'octaves avec regard en avant d'une octave, ordre interne libre (`lookahead.py`) | SAT à N=64 et 128, mais sommet non contraint : non concluant |

**Certificat fini (d ∈ {0,1}, ABJ, `minD1.py`)** : l'ansatz est déjà contradictoire sur l'ensemble de 53 entiers
X = {1–20, 22–26, 28–33, 36, 38–46, 48–53, 58, 62, 63, 66, 74, 76} (en n'utilisant que les PA contenues dans X).
Énoncé formalisable : *aucune partition ℕ = A ⊔ B où chaque part est ordonnée selon (⌊log₂ n⌋ − d(n), ρ(n)) avec
d(n) ∈ {0,1} n'évite les 3-PA monotones* ; preuve = vérification finie sur X (2^53·2^53 cas bruts, donc certificat
SAT/DRAT plutôt que `decide`).

Lecture : avec un ordre interne fixe de type ABJ, un regard en avant d'au plus 1 ou 2 octaves est rigoureusement exclu
(d ≤ 1 : UNSAT à 128 ; d ≤ 2 : UNSAT à 384) ; d ≤ 3 survit jusqu'à 512 sans structure exploitable, et
les automates de petite taille le sont aussi (2 octaves, ≤ 6 états, N=128). Un témoin OUI, s'il existe, demande un ordre
interne non ABJ et/ou un regard en avant non borné : pas trouvé.

**Partitions aléatoires.** Pour S aléatoire de densité 1/2 ou 0,7, le CSP local (F = S∩[1,f] placé d'abord,
W = S∩[N,cN]) est UNSAT sur 8 graines sur 8 pour chaque fenêtre testée, de [32,128] à [200,440] (`randset.py`). Les
partitions aléatoires sont donc sans espoir (empirique) : un ensemble aléatoire n'est pas 3-permutable, sans preuve à ce stade.

### B. Côté NON : le gadget de paire

- Étendu : le bloc (t, 2t−2] avec E = {e, e+1} est infaisable pour t ∈ {56, 64, 80, 96, 128} et
  e/t ∈ {0,13, …, 0,49} (54 cas sur 55 ; seule exception t=56, e=7) (`bigt.py`).
- **Ce n'est pas un motif fini invariant d'échelle.** Toutes les configurations « génériques » sont SAT : familles
  αt + γe + β (offsets |β| ≤ 20, `generic.py`, `generic2.py`), version 1D à θ = e/t fixé (1/2, 1/4, 1/8 ; `gen1d.py`),
  et E fixe borné (`fixedE.py`). Les noyaux minimaux (29 à 38 points) contiennent un intervalle plein de longueur ≈ 3t/8
  (vers [13t/8, 2t]). Toute preuve pour tout t doit donc traiter une portion dense de taille Θ(t) du bloc ; une
  réduction « un certificat SAT par classe de résidus » n'est pas possible.
- Couverture si le gadget était prouvé : avec le Lemme B, l'ensemble E du bloc I_k contient tout l'intervalle
  [u/2 + O(1), u] (u = t_{k−2}). Il contient donc une paire {⌊t/2^j⌋, ⌊t/2^j⌋+1} pour un j ≥ 2. Le gadget pour
  θ = 1/4 seul tue I_k dès que le bloc précédent I_{k−1} a un rapport ≤ 4. Avec θ = 2^{−j} pour j ≤ J, un témoin
  par blocs-intervalles devrait avoir tous ses rapports > 2^J. Le cas des grands rapports reste ouvert (tests
  ponctuels UNSAT seulement).

### Bilan de la manche 2 : impasse documentée
Aucun témoin OUI dans les familles structurées testées (plusieurs sont exclues rigoureusement). Le gadget de paire
reste empiriquement vrai mais n'a pas de preuve par motif fini. Prochaine idée crédible :
(i) prouver le gadget via un lemme de structure des ordres sans PA d'un intervalle (le premier élément f impose
f+2d ≺ f+d ; le dernier impose ℓ+d ≺ ℓ+2d), en remontant depuis la zone haute [2t−e, 2t] où tout élément est requis ;
(ii) côté OUI, ordre interne appris (non ABJ) avec un regard en avant non borné, cherché par SAT en imposant une
**auto-similarité exacte** (structure à l'échelle 2N image de celle à l'échelle N) pour neutraliser le sommet libre.

---

## Manche 3 — auto-similarité exacte (OUI) et lemme de bout (NON)

Scripts : `/tmp/claude-0/-home-user/1a158798-de17-5a68-8494-3ec600d9b07c/scratchpad/e197/code3/` (solveurs lancés en `nice -n 10`, 1 à 2 processus).

### 1. OUI : règles finies apprises (`autom3.py`, `verify.py`)

Ansatz : la règle est une table finie, pas des valeurs par entier.
- Un automate MSD à K états lit les chiffres de n après le 1 de tête et donne la couleur c(n) et un regard en avant d(n) ≤ D.
  L'étage est s(n) = ⌊log₂ n⌋ + 1 − d(n). Les étages sont finis, donc l'ordre est de type ω.
- L'ordre interne d'un étage est un **ordre d'arbre LSD avec retournements** φ, appris par un second automate à KL états
  sur les bits de poids faible.
  *Fait prouvé :* tout ordre d'arbre LSD, quel que soit φ, est sans PA monotone sur ℤ. Pour une PA (x, x+d, x+2d) avec
  ν₂(d) = v, les trois termes passent par le même nœud de profondeur v, et le terme médian part dans l'autre fils.
  ABJ est le cas φ ≡ 0.

| D | (K, KL) | résultat |
|---|---|---|
| 1 | (2,2), (4,2), (4,4), (6,4) | UNSAT dès N=64 |
| 2 | (4,2) | SAT à 64, UNSAT à 128 |
| 2 | (6,2) | SAT à 128, **UNSAT à 256** (568 882 clauses, 545 s) |
| 2 | (6,4) | SAT à 128, **UNSAT à 256** (571 585 clauses, 667 s) |

Les règles candidates trouvées à N=128, soit (D,K,KL) = (2,6,2) et (2,6,4), ont été vérifiées directement (R1) :
**toutes deux tombent sur la PA monotone (15, 129, 243)**, juste au-dessus de la fenêtre. Aucune règle auto-similaire
de cette taille ne tient au-delà de 2^8. Pour la suite, il faudrait des automates plus gros, en base 4, ou un ordre
interne d'un autre type (non arborescent).

### 2. NON : réduction exacte du gadget à un lemme sur les permutations d'un intervalle

**Lemme U (normalisé).** Pour m ≥ 31, aucune permutation sans 3-PA monotone de [1, m] ne vérifie
`{m−5,…,m} ≺ 1`, `{m−3,…,m} ≺ 2`, `{m−1, m} ≺ 3` (≺ = « placé avant »).
C'est exactement le bloc (t, 2t−1] avec E = [1, 8], translaté de −t, avec m = t−1 ; ces 12 précédences sont celles de R1.
Il suffit de 5 à 6 de ces précédences, toujours entre éléments de parités opposées. Par exemple, pour m=137 :
{m−3, m−5} ≺ 1, {m, m−2} ≺ 2, m−1 ≺ 3.
- **Vérifié (SAT, CaDiCaL) pour tout 31 ≤ m ≤ 230** (`lemmaU.py`, < 3 s par m).
- Pour m < 31, faisable pour m ∈ {21–23, 25–27, 29, 30} ; infaisable pour m = 20, 24, 28.
- Avec E = [1, 4], c'est faisable jusqu'à t = 128 ; avec E = [1, 16], infaisable dès t = 24 (`uL.py`).
- Certificats minimaux (`minU.py`, `minU2.py`) : environ 0,5 m à 0,6 m éléments, formés de **deux intervalles de bout**
  ≈ [1, 0,37m] et [0,63m, m], sans tiers médian. Ce n'est donc pas un motif borné, mais c'est une structure nette.

**Lemme de propagation (prouvé).** Notons Inf(t, L) : « le bloc (t, 2t−1] avec E = [1, L+1] est infaisable ».
- Les pairs de (2s, 4s−1] forment 2·(s, 2s−1] avec E' = [1, ⌊(L+1)/2⌋], d'où Inf(s, L') ⇒ Inf(2s, L) si L ≥ 2L'+1.
- Les impairs de (2s−1, 4s−3] forment, via n ↦ (n+1)/2, le bloc (s, 2s−1] avec E' = [1, ⌊L/2⌋+1], d'où
  Inf(s, L') ⇒ Inf(2s−1, L) si L ≥ 2L'.
Comme Inf(s, 7) est vérifié pour s ∈ [32, M+1], on obtient Inf(t, 2^{k+3}−1) pour tout t ∈ [31·2^k + 1, (M+1)·2^k].

**Théorème C (prouvé, modulo les calculs SAT).** On considère une partition en blocs-intervalles alternés, avec des blocs
de longueur ≥ 2, chaque part étant ordonnée bloc par bloc dans l'ordre croissant.
(a) Si le lemme U vaut pour tout m ≥ 31, une telle partition n'est jamais un témoin.
(b) Sans condition : un témoin de ce type a tous ses rapports de blocs t_j/t_{j−1} finalement > R₀ ≈ (M+1)/32, soit **R₀ ≈ 7 avec M = 230**. En particulier, la partition dyadique (rapport 2) et toute partition en blocs-intervalles de rapports bornés par 7 sont exclues sans condition.
*Preuve.* Par le Lemme B, I_k = (t, T] avec T ≥ 2t − c, et E ⊇ I_{k−2} ⊇ [u − L, u], où u = t_{k−2} et L ≤ (u − c)/2.
On translate de −(u − L − 1) : E devient [1, L+1] et le bloc contient (t', 2t'−1] avec t' = t − u + L + 1.
- (a) On prend L = 7, et le lemme U s'applique à m = t' − 1.
- (b) La propagation demande L + 1 ≥ 16t'/(M+1). C'est possible dès que t/u ≤ (M+1)/32. Si r_{k−1} = t/u ≤ R₀,
  le bloc I_k est infaisable. ∎

Ce théorème couvre les partitions dyadiques et toutes leurs variantes par blocs-intervalles (pour les ordres par blocs).
**Il reste à prouver** le lemme U pour tout m. Une induction directe par restriction aux pairs ou impairs ne se referme
pas : les hypothèses restreintes s'affaiblissent en {T3 ≺ 1, T1 ≺ 2} et {T2 ≺ 1}. Il faudrait une hypothèse
auto-reproductrice adossée aux deux intervalles de bout.

---

## Manche 4 — tentative de preuve du lemme U pour tout m (environ 10 appels)

Scripts : `/tmp/claude-0/-home-user/1a158798-de17-5a68-8494-3ec600d9b07c/scratchpad/e197/code4/`.
Notation : H_K(m) = « (m−i) ≺ (1+j) pour tout i + 2j ≤ K » ; le lemme U est « H_5(m) infaisable pour m ≥ 31 ».

### Ce qui est établi

**Lemme d'extrémités proportionnel (prouvé, base vérifiée par SAT).** Pour k ≥ 0 et
m ∈ [114·2^k + 1, 230·2^k], aucune permutation sans 3-PA monotone de [1, m] ne place ses 6·2^k plus grands éléments
avant ses 2^{k+1}+1 plus petits. Pour tout m ≥ 115, c'est une proportion fixe : environ m/38 à m/19 en haut et
m/115 à m/57 en bas.
*Preuve.* Récurrence sur k par restriction aux impairs, n ↦ (n+1)/2, m' = ⌈m/2⌉.
- Pour m pair, les T = 6·2^{k+1} plus grands contiennent exactement T/2 impairs.
- Pour m impair, ils en contiennent ⌈T/2⌉.
- Les U = 2^{k+2}+1 plus petits contiennent ⌈U/2⌉ = 2^{k+1}+1 impairs.
- Ces impairs deviennent les plus grands et les plus petits de [1, m'], avec m' dans la plage du rang k. La restriction
  est encore sans PA monotone. Contradiction par l'hypothèse de récurrence.
- Base k = 0 : le rectangle (6, 3) contient H_5, et H_5 est infaisable pour 31 ≤ m ≤ 230 (Manche 3). ∎

Les hypothèses proportionnelles « haut ⌊am⌋ avant bas ⌈bm⌉ » sont donc stables par moitié. Expérimentalement, elles sont
infaisables dès a = 0,1, b = 0,02 (m ≥ 64) (`galpha.py`).

### Le trou exact

Le lemme U est une contrainte de **taille fixe** à une échelle m arbitraire. La restriction aux pairs ou aux impairs la
fait rétrécir (pas de récurrence directe). Il faut un **lemme d'amplification** : contrainte fixe ⇒ contrainte
proportionnelle, après quoi le lemme proportionnel conclut. Indices obtenus :

1. **Pas de preuve locale.** La propagation unitaire ne dérive rien au-delà des 12 hypothèses, et le sondage à un niveau
   ne réfute pas (`up.py`). Sur les configurations génériques bornées (familles a·q + b, b borné, m = 4q + r), le noyau
   forcé sous H_5 se réduit à H_5 lui-même pour r = 0, 1, 2, 3 (`genbb.py`). L'amplification est donc globale.
2. **Structure 2-adique de la faisabilité** (`hk.py`, m = 16..100) :
   - H_2 est toujours faisable ;
   - H_3 est infaisable exactement pour m ≡ 1, 2 (mod 8), dès m ≥ 41 ;
   - H_4 est infaisable pour m impair ou m ≡ 2 (mod 8), dès m ≥ 37 ;
   - H_5 est infaisable pour tout m ≥ 31.
   La période 8 suggère une récurrence par moitiés sur la bonne famille.
3. **Amplification observée** (`amplify.py`, `backbone.py`) :
   - Sous H_2 avec m pair (64, 66) : **tous les pairs e ∈ [4, m] sont forcés avant 1**, et les pairs de la moitié basse
     avant 3. Pour e ≤ m/2, par R1 en e, e ≺ 1 équivaut à e ≺ 2e−1.
   - Sous H_4 avec m ≡ 0 (mod 8) (m = 64, 96, 128) : m−i ≺ 1 pour tout i ≤ m/2 avec i ≢ 3 (mod 4) (et i = 3), et
     m−i ≺ 2, 3 pour tout i pair ≤ m/2.
   - À m = 64, la grille montre de plus 2 ≺ m−3 forcé, ce qui contredit directement la précédence (3,1) de H_5. Sous
     réserve de vérifier « H_4(m) ⇒ 2 ≺ m−3 » pour tout m ≡ 0 (mod 8) (seul m = 64 est vérifié), le cas m ≡ 0 (mod 8)
     du lemme U s'y ramène.
   - Le cas m impair ou ≡ 2 (mod 8) se ramène à H_4.

**Énoncé à prouver pour fermer le Théorème C(a).** Il suffit d'une famille d'amplifications positives valables pour
tout m, par exemple :
- « H_2(m), m pair ⇒ tout pair e ∈ [4, m] précède 1 » ;
- son analogue pour m impair ;
- « H_4(m), m ≡ 0, 4, 6 (mod 8) ⇒ 2 ≺ m−3 ou une autre précédence contraire à H_5 ».
Chacun est un énoncé positif sur une classe faisable : il peut se prêter à une récurrence par moitiés, ce que l'énoncé
négatif U ne permet pas. Non prouvé à ce stade.
