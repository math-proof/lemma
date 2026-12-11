import Lemma.Random.IsVaR.Lt_1.Le0
import Lemma.Random.IsQuantile.IsVaR
import Initialize.Tactic.Attr.Basic
open MeasureTheory


@[path]
private lemma main
  {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {α : ℝ}
-- given
  (h₀ : 0 ≤ α)
  (h₁ : α < 1)
  (X : Ω → ℝ) :
-- imply
  (quantile μ X α).Nonempty := by
-- proof
  exact ⟨finVaR μ X α, Random.IsQuantile.IsVaR (Random.IsVaR.Lt_1.Le0 h₀ h₁)⟩


-- created on 2026-09-26
-- updated on 2026-11-17
