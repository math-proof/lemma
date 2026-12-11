import Class.Probability.Quantile
import Lemma.Random.AddRealLtRealGe.eq.One
open MeasureTheory Random


@[path]
private lemma main
  [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}
  {α q : ℝ}
-- given
  (h₀ : α ≤ μ.real {ω | X ω ≤ q})
  (h₁ : μ.real {ω | X ω < q} ≤ α) :
-- imply
  IsQuantile μ X α q :=
-- proof
  ⟨h₀, by linarith [h₁, AddRealLtRealGe.eq.One (μ := μ) X q]⟩


-- created on 2026-09-26
-- updated on 2026-12-11
