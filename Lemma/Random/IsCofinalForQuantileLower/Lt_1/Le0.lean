import Lemma.Random.IsVaR_FinVaR.of.Lt_1.Ge_0
import Lemma.Random.IsQuantile.IsVaR
open MeasureTheory Random


@[path]
private lemma main
  [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {α : ℝ}
-- given
  (h₀ : α ≥ 0)
  (h₁ : α < 1)
  (X : Ω → ℝ) :
-- imply
  IsCofinalFor (quantileLower μ X α) (quantile μ X α) := by
-- proof
  intro _ h
  exact ⟨finVaR μ X α, IsQuantile.IsVaR (IsVaR_FinVaR.of.Lt_1.Ge_0 h₀ h₁), (IsVaR_FinVaR.of.Lt_1.Ge_0 h₀ h₁).isGreatest.2 h⟩


-- created on 2026-09-26
-- updated on 2026-12-11
