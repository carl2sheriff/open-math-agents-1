import OMAStatements.S_oeis_a267855

section Aux
open OMA.S_oeis_a267855

lemma rule_iff (l c r : Bool) : ruleOut 230 l c r = true ↔
    ¬ ((l = true ∧ ¬ c = true ∧ ¬ r = true) ∨ (¬ l = true ∧ c = true ∧ r = true) ∨
      (¬ l = true ∧ ¬ c = true ∧ ¬ r = true)) := by
  cases l <;> cases c <;> cases r <;> decide

def P (t : ℕ) (i : ℤ) : Prop :=
  -(t : ℤ) ≤ i ∧ i ≤ 0 ∧ ¬ (i ≤ -1 ∧ (((t : ℤ) % 2 = 0 ∧ -i ≤ (t : ℤ) - 1 ∧ (-i - t + 1) % 4 = 0) ∨
    ((t : ℤ) % 2 = 1 ∧ -i ≤ (t : ℤ) - 3 ∧ (-i - t + 3) % 4 = 0)))

lemma cell_iff (t : ℕ) : ∀ i, cell 230 t i = true ↔ P t i := by
  induction t with
  | zero =>
    intro i
    simp only [cell, P]
    by_cases h : i = 0
    · simp [h]
    · simp [h]
      omega
  | succ t ih =>
    intro i
    show ruleOut 230 (cell 230 t (i - 1)) (cell 230 t i) (cell 230 t (i + 1)) = true ↔ _
    rw [rule_iff, ih, ih, ih]
    unfold P
    push_cast
    omega

lemma cell_on (t : ℕ) (i : ℤ) (h : P t i) : cell 230 t i = true := (cell_iff t i).2 h
lemma cell_off (t : ℕ) (i : ℤ) (h : ¬ P t i) : cell 230 t i = false := by
  have := mt (cell_iff t i).1 h
  simpa using this

def b (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), if cell 230 n (-(k : ℤ)) then (2 : ℤ) ^ k else 0

lemma a_eq (n : ℕ) : a n = 2 ^ n * b n := by
  unfold a b
  rw [← Finset.sum_subset (Finset.range_subset_range.2 (show n + 1 ≤ 2 * n + 1 by omega))]
  · rw [← Finset.sum_range_reflect, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.1 hk
    have e1 : ((n + 1 - 1 - k : ℕ) : ℤ) - n = -(k : ℤ) := by omega
    have e2 : 2 * n - (n + 1 - 1 - k) = n + k := by omega
    rw [e1, e2]
    split_ifs <;> simp [pow_add]
  · intro j hj hj2
    have hj' := Finset.mem_range.1 hj
    simp only [Finset.mem_range, not_lt] at hj2
    have : cell 230 n ((j : ℤ) - n) = false := by
      apply cell_off
      unfold P
      omega
    simp [this]

lemma b_rec (m : ℕ) : b (m + 4) = b m +
    (if m % 2 = 0 then 2 ^ (m + 4) + 2 ^ (m + 2) + 2 ^ (m + 1) else 2 ^ (m + 4) + 2 ^ (m + 3) + 2 ^ (m + 2)) := by
  unfold b
  rw [show m + 4 + 1 = m + 1 + 1 + 1 + 1 + 1 by omega]
  simp only [Finset.sum_range_succ _ (m + 1 + 1 + 1 + 1)]
  rw [Finset.sum_range_succ _ (m + 1 + 1 + 1), Finset.sum_range_succ _ (m + 1 + 1),
    Finset.sum_range_succ _ (m + 1)]
  have hs : ∑ k ∈ Finset.range (m + 1), (if cell 230 (m + 4) (-(k : ℤ)) then (2 : ℤ) ^ k else 0)
      = ∑ k ∈ Finset.range (m + 1), (if cell 230 m (-(k : ℤ)) then (2 : ℤ) ^ k else 0) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.1 hk
    have : cell 230 (m + 4) (-(k : ℤ)) = cell 230 m (-(k : ℤ)) := by
      rw [Bool.eq_iff_iff, cell_iff, cell_iff]
      unfold P
      push_cast
      omega
    rw [this]
  rw [hs]
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · have c1 : cell 230 (m + 4) (-((m + 1 : ℕ) : ℤ)) = true := cell_on _ _ (by unfold P; push_cast; omega)
    have c2 : cell 230 (m + 4) (-((m + 1 + 1 : ℕ) : ℤ)) = true := cell_on _ _ (by unfold P; push_cast; omega)
    have c3 : cell 230 (m + 4) (-((m + 1 + 1 + 1 : ℕ) : ℤ)) = false := cell_off _ _ (by unfold P; push_cast; omega)
    have c4 : cell 230 (m + 4) (-((m + 1 + 1 + 1 + 1 : ℕ) : ℤ)) = true := cell_on _ _ (by unfold P; push_cast; omega)
    rw [c1, c2, c3, c4]
    simp only [h, if_true, Bool.false_eq_true, if_false]
    ring
  · have c1 : cell 230 (m + 4) (-((m + 1 : ℕ) : ℤ)) = false := cell_off _ _ (by unfold P; push_cast; omega)
    have c2 : cell 230 (m + 4) (-((m + 1 + 1 : ℕ) : ℤ)) = true := cell_on _ _ (by unfold P; push_cast; omega)
    have c3 : cell 230 (m + 4) (-((m + 1 + 1 + 1 : ℕ) : ℤ)) = true := cell_on _ _ (by unfold P; push_cast; omega)
    have c4 : cell 230 (m + 4) (-((m + 1 + 1 + 1 + 1 : ℕ) : ℤ)) = true := cell_on _ _ (by unfold P; push_cast; omega)
    rw [c1, c2, c3, c4]
    have h0 : ¬ m % 2 = 0 := by omega
    simp only [h0, if_true, Bool.false_eq_true, if_false]
    ring

lemma a_rec (m : ℕ) : (a (m + 6) : ℚ) = 16 * a (m + 4) + 16 * a (m + 2) - 256 * a m := by
  have h1 := b_rec m
  have h2 := b_rec (m + 2)
  have h3 : a (m + 6) = 16 * a (m + 4) + 16 * a (m + 2) - 256 * a m := by
    rw [a_eq, a_eq, a_eq, a_eq]
    show 2 ^ (m + 2 + 4) * b (m + 2 + 4) = _
    rw [h2, show m + 4 = m + 4 from rfl]
    rw [h1]
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · have h' : (m + 2) % 2 = 0 := by omega
      simp only [h, h', if_true]
      ring
    · have h' : (m + 2) % 2 = 1 := by omega
      simp [h, h']
      ring
  exact_mod_cast h3

lemma a0 : a 0 = 1 := by decide
lemma a1 : a 1 = 6 := by decide
lemma a2 : a 2 = 20 := by decide
lemma a3 : a 3 = 120 := by decide
lemma a4 : a 4 = 368 := by decide
lemma a5 : a 5 = 1888 := by decide

end Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a267855.main := by
  open OMA.S_oeis_a267855 in
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have := a_rec m
    simpa using this
  · ext n
    have hm : (1 - 2 * PowerSeries.X) * (1 + 2 * PowerSeries.X) * (1 - 4 * PowerSeries.X) * (1 + 4 * PowerSeries.X) * (1 + 4 * PowerSeries.X ^ 2 : PowerSeries ℚ)
        = 1 - 16 * PowerSeries.X ^ 2 - 16 * PowerSeries.X ^ 4 + 256 * PowerSeries.X ^ 6 := by ring
    rw [hm]
    have hm2 : PowerSeries.mk (fun n => (a n : ℚ)) * (1 - 16 * PowerSeries.X ^ 2 - 16 * PowerSeries.X ^ 4 + 256 * PowerSeries.X ^ 6 : PowerSeries ℚ) =
        PowerSeries.mk (fun n => (a n : ℚ)) - PowerSeries.C (16 : ℚ) * (PowerSeries.mk (fun n => (a n : ℚ)) * PowerSeries.X ^ 2)
        - PowerSeries.C (16 : ℚ) * (PowerSeries.mk (fun n => (a n : ℚ)) * PowerSeries.X ^ 4)
        + PowerSeries.C (256 : ℚ) * (PowerSeries.mk (fun n => (a n : ℚ)) * PowerSeries.X ^ 6) := by
      simp only [map_ofNat]; ring
    rw [hm2]
    have hr : (1 + 6 * PowerSeries.X + 4 * PowerSeries.X ^ 2 + 24 * PowerSeries.X ^ 3 + 32 * PowerSeries.X ^ 4 - 128 * PowerSeries.X ^ 5 : PowerSeries ℚ)
        = 1 + PowerSeries.C (6 : ℚ) * PowerSeries.X + PowerSeries.C (4 : ℚ) * PowerSeries.X ^ 2 + PowerSeries.C (24 : ℚ) * PowerSeries.X ^ 3
          + PowerSeries.C (32 : ℚ) * PowerSeries.X ^ 4 - PowerSeries.C (128 : ℚ) * PowerSeries.X ^ 5 := by
      simp only [map_ofNat]
    rw [hr]
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk,
      PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    rcases n with _ | _ | _ | _ | _ | _ | m
    · simp [a0]
    · simp [a1]
    · simp [a2, a0]; norm_num
    · simp [a3, a1]; norm_num
    · simp [a4, a2, a0]; norm_num
    · simp [a5, a3, a1]; norm_num
    · have := a_rec m
      simp [show m + 6 - 2 = m + 4 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 6 = m by omega]
      linarith
