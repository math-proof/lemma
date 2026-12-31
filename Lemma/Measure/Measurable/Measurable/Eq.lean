import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  [MeasurableSpace α] [MeasurableSpace β]
  {f g : α → β}
-- given
  (h₀ : f = g)
  (h₁ : Measurable f) :
-- imply
  Measurable g := by
-- proof
  rw [←h₀]
  exact h₁


-- created on 2026-09-18
-- updated on 2026-12-31
