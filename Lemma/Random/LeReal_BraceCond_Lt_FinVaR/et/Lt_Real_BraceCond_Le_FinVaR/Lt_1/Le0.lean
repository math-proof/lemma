import Lemma.Random.NonemptyPropertyImageUniv_FilterFun_LeReal_BraceCond_Lt.Le0
import Lemma.Random.Lt_Sup'UnivUnivNonempty.LtReal_BraceCond_Le
import Def.Probability.Decision.Risk.ValueAtRisk
open MeasureTheory Random


@[path]
private lemma main
  [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}
  {α : ℝ}
-- given
  (h₀ : α ≥ 0)
  (h₁ : α < 1) :
-- imply
  μ.real {ω | X ω < finVaR μ X α} ≤ α ∧ α < μ.real {ω | X ω ≤ finVaR μ X α} := by
-- proof
  have := nonempty_of_isProbabilityMeasure μ
  have hS := NonemptyPropertyImageUniv_FilterFun_LeReal_BraceCond_Lt.Le0 (μ := μ) h₀ X
  unfold finVaR
  rw [dite_eq_left hS]
  refine ⟨(Finset.mem_filter.mp (Finset.max'_mem _ hS)).2, not_le.mp fun hg => ?_⟩
  obtain ⟨ω₀, -, hω₀⟩ := Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty X
  let T := (Finset.univ.image X).filter (Finset.max' _ hS < ·)
  have hT : T.Nonempty := ⟨X ω₀, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem X (Finset.mem_univ ω₀), hω₀ ▸ Lt_Sup'UnivUnivNonempty.LtReal_BraceCond_Le (μ := μ) (lt_of_le_of_lt hg h₁)⟩⟩
  obtain ⟨hq, hq'⟩ := Finset.mem_filter.mp (T.min'_mem hT)
  have hsubset : {ω | X ω < T.min' hT} ⊆
    {ω | X ω ≤ Finset.max' ((Finset.univ.image X).filter fun t => μ.real {ω | X ω < t} ≤ α) hS} := by
    intro ω hω
    exact not_lt.mp fun hc =>
      (T.min'_le (X ω) (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem X (Finset.mem_univ ω), hc⟩)).not_gt hω
  apply (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hq, _⟩)).not_gt hq'
  exact (measureReal_mono hsubset (measure_ne_top μ _)).trans hg


-- created on 2026-09-26
-- updated on 2026-12-11
