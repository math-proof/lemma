import Lemma.Random.RealLt_Inf'.eq.Zero
open MeasureTheory Random


@[path]
private lemma main
  [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {α : ℝ}
-- given
  (h₀ : α ≥ 0)
  (X : Ω → ℝ) :
-- imply
  ((Finset.univ.image X).filter fun t => μ.real {ω | X ω < t} ≤ α).Nonempty := by
-- proof
  have := nonempty_of_isProbabilityMeasure μ
  obtain ⟨ω₀, -, h⟩ := Finset.univ.exists_mem_eq_inf' Finset.univ_nonempty X
  refine ⟨X ω₀, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem X (Finset.mem_univ ω₀), ?_⟩⟩
  simpa only [← h, RealLt_Inf'.eq.Zero (μ := μ) X] using h₀


-- created on 2026-09-26
-- updated on 2026-11-17
