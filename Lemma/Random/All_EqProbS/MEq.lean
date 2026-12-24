import Syntax.Probability.Probability
open MeasureTheory


@[path]
private lemma main
  [MeasurableSpace Ω]
  [ReferenceMeasure α]
  {π : Measure Ω} {x y : Ω → α} [SinglePSpace π x] [SinglePSpace π y]
-- given
  (h : x =ᵐ[π] y) :
-- imply
  ∀ a, ℙ[π](x = a) = ℙ[π](y = a) := by
-- proof
  intro a
  unfold Measure.prob
  rw [Measure.map_congr h]


-- created on 2020-12-13
-- updated on 2026-12-24
