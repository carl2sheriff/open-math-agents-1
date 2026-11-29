import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R1

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3 : the dilated elliptic coefficients
-- n ↦ a(g n) are combinations of the dilations of a by the divisors of g. Credit: @carl2sheriff

/-!
# Hecke recurrence of the L-coefficients of an elliptic curve over `ℚ` at a prime

For a prime `p`, the coefficients `f = E.LFunction` satisfy
`f (p * m) = A * f m - C * (if p ∣ m then f (m / p) else 0)`.

## The argument

* `inv_coeff`: the inverse of `1 - a X + c X ^ 2` has coefficients `1, a, ...` with
  `c (j+2) = a c (j+1) - c c j`; `localPolynomial_form`: every local polynomial has this shape.
* `card_residue`: the residue field of `v.adicCompletionIntegers ℚ` has `primesEquiv v` elements
  (via `padicIntEquiv` and `PadicInt.residueField`), so the Euler product is indexed by primes.
* `LFunction_prime_pow`: `f (p ^ j)` is the `j`-th coefficient of the local series at the unique
  place above `p`, the other local factors being `1` on powers of `p` (`conv_pow`), using the
  pointwise convergence `tendsTo_eulerProduct_ofPowerSeries`.
* `recurrence`: `f p = a` and the local recurrence, with `c = p` (good reduction) or `0`.
-/

namespace OMA.HeckeH1

section
open ArithmeticFunction IsDedekindDomain NumberField PowerSeries

theorem inv_coeff (a c : ℤ) :
    coeff 0 (invOfUnit (1 - C a * X + C c * X ^ 2 : PowerSeries ℤ) 1) = 1 ∧
    coeff 1 (invOfUnit (1 - C a * X + C c * X ^ 2 : PowerSeries ℤ) 1) = a ∧
    ∀ j, coeff (j+2) (invOfUnit (1 - C a * X + C c * X ^ 2 : PowerSeries ℤ) 1) =
      a * coeff (j+1) (invOfUnit (1 - C a * X + C c * X ^ 2 : PowerSeries ℤ) 1) -
      c * coeff j (invOfUnit (1 - C a * X + C c * X ^ 2 : PowerSeries ℤ) 1) := by
  set s := invOfUnit (1 - C a * X + C c * X ^ 2 : PowerSeries ℤ) 1
  have h : (1 - C a * X + C c * X ^ 2 : PowerSeries ℤ) * s = 1 :=
    mul_invOfUnit _ _ (by simp)
  have h' : s = 1 + C a * (X * s) - C c * (X * (X * s)) := by linear_combination h
  refine ⟨?_, ?_, fun j => ?_⟩
  · have := congrArg (coeff 0) h'
    simp only [map_sub, map_add, coeff_C_mul, coeff_zero_X_mul, coeff_one] at this
    simpa using this
  · have := congrArg (coeff 1) h'
    simp only [map_sub, map_add, coeff_C_mul, coeff_succ_X_mul, coeff_zero_X_mul,
      coeff_one] at this
    have h0 : constantCoeff s = 1 := by simp [s, constantCoeff_invOfUnit]
    simpa [h0] using this
  · have := congrArg (coeff (j+2)) h'
    simp only [map_sub, map_add, coeff_C_mul, coeff_succ_X_mul, coeff_one] at this
    simp at this
    linear_combination this

theorem localPolynomial_form {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) :
    ∃ a c : ℤ, (c = (Nat.card (IsLocalRing.ResidueField R) : ℤ) ∨ c = 0) ∧
      (W.localPolynomial R : PowerSeries ℤ) = 1 - C a * X + C c * X ^ 2 := by
  unfold WeierstrassCurve.localPolynomial
  split_ifs
  · refine ⟨(Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 -
      Nat.card ((W.minimal R).reduction R).toAffine.Point,
      Nat.card (IsLocalRing.ResidueField R), Or.inl rfl, ?_⟩
    simp only [Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_one,
      Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow]
  · exact ⟨1, 0, Or.inr rfl, by simp⟩
  · exact ⟨-1, 0, Or.inr rfl, by simp⟩
  · exact ⟨0, 0, Or.inr rfl, by simp⟩

theorem card_residue (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  have : Fact (Nat.Prime (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  rw [Nat.card_congr ((IsLocalRing.ResidueField.mapEquiv
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv).trans
    PadicInt.residueField).toEquiv, Nat.card_zmod]

theorem conv_pow (f g : ArithmeticFunction ℤ) {p : ℕ} (hp : p.Prime)
    (hg : ∀ i, g (p ^ i) = (1 : ArithmeticFunction ℤ) (p ^ i)) (j : ℕ) :
    (f * g) (p ^ j) = f (p ^ j) := by
  have hg1 : g 1 = 1 := by simpa using hg 0
  rw [mul_apply, Finset.sum_eq_single (p ^ j, 1)]
  · simp [hg1]
  · rintro ⟨x, y⟩ hxy hne
    rw [Nat.mem_divisorsAntidiagonal] at hxy
    obtain ⟨b, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 (Dvd.intro_left x hxy.1)
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp only [pow_zero, mul_one] at hxy
      exact absurd (by rw [hxy.1, pow_zero]) hne
    · rw [hg b, one_apply_ne (Nat.one_lt_pow hb.ne' hp.one_lt).ne', mul_zero]
  · intro h
    exact absurd (Nat.mem_divisorsAntidiagonal.2 ⟨mul_one _, pow_ne_zero _ hp.ne_zero⟩) h

theorem LFunction_eq (W : WeierstrassCurve ℚ) :
    W.LFunction = eulerProduct (fun v : HeightOneSpectrum (𝓞 ℚ) =>
      ofPowerSeries (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
        ((W.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ))) := by
  unfold WeierstrassCurve.LFunction WeierstrassCurve.localEulerFactor
  simp only [card_residue]

theorem LFunction_mult (W : WeierstrassCurve ℚ) : W.LFunction.IsMultiplicative := by
  rw [LFunction_eq]
  refine isMultiplicative_eulerProduct _ fun v => ?_
  exact isMultiplicative_ofPowerSeries_of_isPrimePow _
    (Rat.HeightOneSpectrum.primesEquiv v).2.isPrimePow _
    (by simp [WeierstrassCurve.localPowerSeries, constantCoeff_invOfUnit])

theorem LFunction_prime_pow (W : WeierstrassCurve ℚ) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    W.LFunction (p ^ j) = coeff j ((W.baseChange
      ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes) : HeightOneSpectrum (𝓞 ℚ)).adicCompletion
        ℚ)).localPowerSeries
      ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes) :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ)) := by
  classical
  set v0 : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes) with hv0
  let q : HeightOneSpectrum (𝓞 ℚ) → ℕ := fun v => (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
  let s : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ := fun v =>
    (W.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  have hs : ∀ v, constantCoeff (s v) = 1 := fun v => by
    simp [s, WeierstrassCurve.localPowerSeries, constantCoeff_invOfUnit]
  have hq : ∀ v, (q v).Prime := fun v => (Rat.HeightOneSpectrum.primesEquiv v).2
  have hqv0 : q v0 = p :=
    congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply (⟨p, hp⟩ : Nat.Primes))
  have hqne : ∀ v, v ≠ v0 → q v ≠ p := by
    intro v hv h
    apply hv
    apply Rat.HeightOneSpectrum.primesEquiv.injective
    exact (Subtype.ext h : (Rat.HeightOneSpectrum.primesEquiv v : {n : ℕ // n.Prime}) = ⟨p, hp⟩).trans
      (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply (⟨p, hp⟩ : Nat.Primes)).symm
  have hN : Northcott q := ⟨fun b =>
    ((Set.finite_Iic b).preimage Subtype.val_injective.injOn).preimage
      Rat.HeightOneSpectrum.primesEquiv.injective.injOn⟩
  have h1 : ∀ v, v ≠ v0 → ∀ i, ofPowerSeries (q v) (s v) (p ^ i) =
      (1 : ArithmeticFunction ℤ) (p ^ i) := by
    intro v hv i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [hs v]
    · rw [ofPowerSeries_apply (hq v).one_lt, Function.extend_apply', Pi.zero_apply,
        one_apply_ne (Nat.one_lt_pow hi.ne' hp.one_lt).ne']
      rintro ⟨k, hk⟩
      have hd : q v ∣ p ^ i := by
        rcases k with _ | k
        · exact absurd hk.symm (by simpa using (Nat.one_lt_pow hi.ne' hp.one_lt).ne')
        · exact hk ▸ dvd_pow_self _ (Nat.succ_ne_zero k)
      exact hqne v hv ((Nat.prime_dvd_prime_iff_eq (hq v) hp).1 ((hq v).dvd_of_dvd_pow hd))
  have hG : ∀ T : Finset (HeightOneSpectrum (𝓞 ℚ)), v0 ∉ T → ∀ i,
      (∏ v ∈ T, ofPowerSeries (q v) (s v)) (p ^ i) = (1 : ArithmeticFunction ℤ) (p ^ i) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _ i; simp
    | insert w T hw ih =>
      intro hT i
      rw [Finset.prod_insert hw, conv_pow _ _ hp (ih (fun h => hT (Finset.mem_insert_of_mem h)))]
      exact h1 w (fun h => hT (h ▸ Finset.mem_insert_self w T)) i
  obtain ⟨S, hS1, hS2⟩ := ((tendsTo_eulerProduct_ofPowerSeries q s hs (p ^ j)).and
    (Filter.eventually_ge_atTop {v0})).exists
  rw [LFunction_eq]
  change eulerProduct (fun v => ofPowerSeries (q v) (s v)) (p ^ j) = coeff j (s v0)
  rw [← hS1, ← Finset.mul_prod_erase S _ (hS2 (Finset.mem_singleton_self v0)),
    conv_pow _ _ hp (hG _ (Finset.notMem_erase v0 S))]
  have := ofPowerSeries_apply_pow (R := ℤ) (hq v0).one_lt (s v0) j
  rw [show q v0 = p from hqv0] at this ⊢
  exact this

theorem recurrence (W : WeierstrassCurve ℚ) {p : ℕ} (hp : p.Prime) :
    ∃ a c : ℤ, (c = (p : ℤ) ∨ c = 0) ∧ W.LFunction p = a ∧
      ∀ j, W.LFunction (p ^ (j + 2)) = a * W.LFunction (p ^ (j + 1)) - c * W.LFunction (p ^ j) := by
  obtain ⟨a, c, hc, hac⟩ := localPolynomial_form (R := (Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes) :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ)
    (W.baseChange ((Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes) :
        HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ))
  obtain ⟨-, hc1, hrec⟩ := inv_coeff a c
  refine ⟨a, c, ?_, ?_, fun j => ?_⟩
  · rw [card_residue, show ((Rat.HeightOneSpectrum.primesEquiv
      (Rat.HeightOneSpectrum.primesEquiv.symm (⟨p, hp⟩ : Nat.Primes)) : ℕ)) = p from
      congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply
        (⟨p, hp⟩ : Nat.Primes))] at hc
    exact hc
  · rw [← pow_one p, LFunction_prime_pow W hp, WeierstrassCurve.localPowerSeries, hac, hc1]
  · simp only [LFunction_prime_pow W hp, WeierstrassCurve.localPowerSeries, hac, hrec]

theorem key (f : ArithmeticFunction ℤ) (hf : f.IsMultiplicative) {p : ℕ} (hp : p.Prime)
    (a c : ℤ) (h1 : f p = a) (h2 : ∀ j, f (p ^ (j + 2)) = a * f (p ^ (j + 1)) - c * f (p ^ j))
    (m : ℕ) : f (p * m) = a * f m - c * (if p ∣ m then f (m / p) else 0) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  obtain ⟨k, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
  have hcop : ∀ i, Nat.Coprime (p ^ i) m' := fun i =>
    Nat.Coprime.pow_left i ((Nat.Prime.coprime_iff_not_dvd hp).2 hm')
  rw [← mul_assoc, ← pow_succ', hf.map_mul_of_coprime (hcop _), hf.map_mul_of_coprime (hcop _)]
  cases k with
  | zero => simp [hm', h1, hf.map_one]
  | succ j =>
    have hd : p ∣ p ^ (j + 1) * m' := dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero j)) _
    have hdiv : p ^ (j + 1) * m' / p = p ^ j * m' := by
      rw [pow_succ, mul_assoc, mul_comm p, ← mul_assoc, Nat.mul_div_cancel _ hp.pos]
    rw [if_pos hd, hdiv, hf.map_mul_of_coprime (hcop _), h2]
    ring

/-- `F` is a combination of the dilations `n ↦ [d ∣ n] f (n / d)`, `d ∣ g`. -/
def Rep (f : ArithmeticFunction ℤ) (g : ℕ) (F : ℕ → ℤ) : Prop :=
  ∃ c : ℕ → ℤ, ∀ n, F n = ∑ d ∈ g.divisors, if d ∣ n then c d * f (n / d) else 0

theorem rep_lin {f : ArithmeticFunction ℤ} {g : ℕ} {F G : ℕ → ℤ} (a b : ℤ)
    (hF : Rep f g F) (hG : Rep f g G) : Rep f g (fun n => a * F n - b * G n) := by
  obtain ⟨c1, h1⟩ := hF
  obtain ⟨c2, h2⟩ := hG
  refine ⟨fun d => a * c1 d - b * c2 d, fun n => ?_⟩
  dsimp only
  rw [h1 n, h2 n, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> ring

theorem rep_mono {f : ArithmeticFunction ℤ} {g g' : ℕ} {F : ℕ → ℤ} (hg : g ≠ 0) (hd : g' ∣ g)
    (h : Rep f g' F) : Rep f g F := by
  obtain ⟨c, hc⟩ := h
  have hg' : g' ≠ 0 := ne_zero_of_dvd_ne_zero hg hd
  refine ⟨fun d => if d ∣ g' then c d else 0, fun n => ?_⟩
  rw [hc n, ← Finset.sum_subset (Nat.divisors_subset_of_dvd hg hd)]
  · refine Finset.sum_congr rfl fun d hd' => ?_
    dsimp only
    rw [if_pos (Nat.dvd_of_mem_divisors hd')]
  · intro d _ hd'
    have : ¬ d ∣ g' := fun h => hd' (Nat.mem_divisors.2 ⟨h, hg'⟩)
    simp [this]

theorem filter_dvd_divisors {p g : ℕ} (hp : 0 < p) (hg : g ≠ 0) :
    (p * g).divisors.filter (fun e => p ∣ e) = g.divisors.image (fun k => p * k) := by
  ext e
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
  constructor
  · rintro ⟨⟨hd, -⟩, k, rfl⟩
    exact ⟨k, ⟨(Nat.mul_dvd_mul_iff_left hp).1 hd, hg⟩, rfl⟩
  · rintro ⟨k, ⟨hk, -⟩, rfl⟩
    exact ⟨⟨Nat.mul_dvd_mul_left p hk, Nat.mul_ne_zero hp.ne' hg⟩, dvd_mul_right p k⟩

theorem rep_shift {f : ArithmeticFunction ℤ} {g p : ℕ} {F : ℕ → ℤ} (hp : 0 < p) (hg : g ≠ 0)
    (h : Rep f g F) : Rep f (p * g) (fun n => if p ∣ n then F (n / p) else 0) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun e => if p ∣ e then c (e / p) else 0, fun n => ?_⟩
  have e1 : ∀ e, (if e ∣ n then (if p ∣ e then c (e / p) else 0) * f (n / e) else 0) =
      if p ∣ e then (if e ∣ n then c (e / p) * f (n / e) else 0) else 0 := by
    intro e
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun e _ => e1 e), ← Finset.sum_filter, filter_dvd_divisors hp hg,
    Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hp hxy)]
  dsimp only
  split_ifs with hpn
  · obtain ⟨m, rfl⟩ := hpn
    rw [Nat.mul_div_cancel_left m hp, hc m]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Nat.mul_div_cancel_left _ hp, Nat.mul_dvd_mul_iff_left hp,
      Nat.mul_div_mul_left _ _ hp]
  · symm
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [if_neg]
    exact fun h => hpn (dvd_trans (dvd_mul_right p d) h)

theorem rep_all (f : ArithmeticFunction ℤ)
    (H : ∀ p : ℕ, p.Prime → ∃ a c : ℤ, ∀ m,
      f (p * m) = a * f m - c * (if p ∣ m then f (m / p) else 0)) :
    ∀ g : ℕ, 0 < g → Rep f g (fun n => f (g * n)) := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
  intro hg
  rcases Nat.lt_or_ge 1 g with h1 | h1
  · have hp : g.minFac.Prime := Nat.minFac_prime h1.ne'
    obtain ⟨g', hg'⟩ : g.minFac ∣ g := Nat.minFac_dvd g
    set p := g.minFac
    have hg'0 : 0 < g' := Nat.pos_of_ne_zero (by rintro rfl; simp at hg'; omega)
    have hlt : g' < g := by rw [hg']; nlinarith [hp.two_le]
    have hdg : g' ∣ g := ⟨p, by rw [hg']; ring⟩
    obtain ⟨a, c, hac⟩ := H p hp
    by_cases hpg : p ∣ g'
    · obtain ⟨g'', hg''⟩ := hpg
      have h'' : 0 < g'' := Nat.pos_of_ne_zero (by rintro rfl; simp at hg''; omega)
      have hlt' : g'' < g := by nlinarith [hp.two_le]
      obtain ⟨d, hd⟩ := rep_lin a c (rep_mono hg.ne' hdg (ih g' hlt hg'0))
        (rep_mono hg.ne' ⟨p * p, by rw [hg', hg'']; ring⟩ (ih g'' hlt' h''))
      refine ⟨d, fun n => ?_⟩
      rw [← hd n]
      dsimp only
      rw [hg', mul_assoc, hac, if_pos (dvd_mul_of_dvd_left ⟨g'', hg''⟩ n), hg'',
        show p * g'' * n / p = g'' * n by rw [mul_assoc, Nat.mul_div_cancel_left _ hp.pos]]
    · obtain ⟨d, hd⟩ := rep_lin a c (rep_mono hg.ne' hdg (ih g' hlt hg'0))
        (hg' ▸ rep_shift (p := p) hp.pos hg'0.ne' (ih g' hlt hg'0))
      refine ⟨d, fun n => ?_⟩
      rw [← hd n]
      dsimp only
      rw [hg', mul_assoc, hac]
      congr 2
      by_cases hpn : p ∣ n
      · obtain ⟨m, rfl⟩ := hpn
        rw [if_pos (dvd_mul_of_dvd_right (dvd_mul_right p m) g'), if_pos (dvd_mul_right p m),
          Nat.mul_div_cancel_left m hp.pos, mul_left_comm, Nat.mul_div_cancel_left _ hp.pos]
      · rw [if_neg, if_neg hpn]
        intro h
        rcases (Nat.Prime.dvd_mul hp).1 h with h | h
        · exact hpg h
        · exact hpn h
  · obtain rfl : g = 1 := by omega
    refine ⟨fun d => if d = 1 then 1 else 0, fun n => ?_⟩
    simp

end

end OMA.HeckeH1

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro E _ g hg
  have hm := OMA.HeckeH1.LFunction_mult E
  exact OMA.HeckeH1.rep_all E.LFunction (fun p hp => by
    obtain ⟨a, c, -, h1, h2⟩ := OMA.HeckeH1.recurrence E hp
    exact ⟨a, c, OMA.HeckeH1.key _ hm hp a c h1 h2⟩) g hg
