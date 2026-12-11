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
  (h₀ : IsQuantile μ X α q) :
-- imply
  μ.real {ω | X ω < q} ≤ α := by
-- proof
  linarith [h₀.le_prob_ge, AddRealLtRealGe.eq.One (μ := μ) X q]


-- created on 2026-09-26
-- updated on 2026-12-11
