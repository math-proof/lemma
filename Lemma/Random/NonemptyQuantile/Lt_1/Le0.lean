import Lemma.Random.IsVaR.Lt_1.Le0
import Lemma.Random.IsQuantile.IsVaR
import Initialize.Tactic.Attr.Basic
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
  (quantile μ X α).Nonempty :=
-- proof
  ⟨finVaR μ X α, IsQuantile.IsVaR (IsVaR.Lt_1.Le0 h₀ h₁)⟩


-- created on 2026-09-26
-- updated on 2026-12-12
