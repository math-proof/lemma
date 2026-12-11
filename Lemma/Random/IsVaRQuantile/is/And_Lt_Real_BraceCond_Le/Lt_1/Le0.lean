import Lemma.Random.IsVaRQuantile.is.IsVaR.Lt_1.Le0
open MeasureTheory Random


@[path]
private lemma main
  [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}
  {α v : ℝ}
-- given
  (h₀ : α ≥ 0)
  (h₁ : α < 1) :
-- imply
  IsVaRQuantile μ X α v ↔ μ.real {ω | X ω < v} ≤ α ∧ α < μ.real {ω | X ω ≤ v} := by
-- proof
  rw [IsVaRQuantile.is.IsVaR.Lt_1.Le0 h₀ h₁, IsVaR.is.LeRealLtAndLt_RealLe]


-- created on 2026-09-26
-- updated on 2026-12-11
