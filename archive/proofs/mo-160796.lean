import OMAStatements.S_mo_160796

theorem OMA.aux {α : Type} [MeasurableSpace α] (base : Set (Set α))
    (hb : ∀ U ∈ base, MeasurableSet U) (μ ν : MeasureTheory.Measure α)
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν]
    (h : ∀ U ∈ base, μ U = ν U) {U : Set α}
    (hU : OMA.S_mo_160796.GeneratedDynkin base U) : MeasurableSet U ∧ μ U = ν U := by
  induction hU with
  | basic hu => exact ⟨hb _ hu, h _ hu⟩
  | whole => exact ⟨MeasurableSet.univ, by simp⟩
  | complement _ ih =>
    exact ⟨ih.1.compl, by
      rw [MeasureTheory.prob_compl_eq_one_sub ih.1, MeasureTheory.prob_compl_eq_one_sub ih.1, ih.2]⟩
  | union hd _ ih =>
    refine ⟨MeasurableSet.iUnion fun i => (ih i).1, ?_⟩
    rw [MeasureTheory.measure_iUnion hd (fun i => (ih i).1),
      MeasureTheory.measure_iUnion hd (fun i => (ih i).1)]
    exact tsum_congr fun i => (ih i).2

theorem OMA.solution : type_of% @OMA.S_mo_160796.main := by
  intro α _ base hb μ ν _ _ h U hU
  exact (OMA.aux base hb μ ν h hU).2
