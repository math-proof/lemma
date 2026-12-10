import Syntax.Probability.Probability
open MeasureTheory


@[path]
private lemma main
  [MeasurableSpace Ω]
  [ReferenceMeasure α]
  {π : Measure Ω} {x y : Ω → α} [SinglePSpace π x] [SinglePSpace π y]
-- given
  (h : x = y) :
-- imply
  π.prob x = π.prob y := by
-- proof
  subst h
  rfl

@[path]
private lemma eq
  [MeasurableSpace Ω]
  [ReferenceMeasure α]
  {π : Measure Ω} {x y : Ω → α} [SinglePSpace π x] [SinglePSpace π y]
-- given
  (h : x = y) :
-- imply
  π.prob x = π.prob y := by
-- proof
  subst h
  rfl


-- created on 2023-03-23
-- updated on 2026-12-11
