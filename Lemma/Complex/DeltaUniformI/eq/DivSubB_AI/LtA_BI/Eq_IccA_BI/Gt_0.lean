import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_1_3.Part3
open BoundedInterval TaggedPartition
@[path]
private lemma main
  {I: BoundedInterval}
  {n: ℕ}
  {i: Fin n}
-- given
  (h₀: n > 0)
  (h₁: I = Icc I.a I.b)
  (h₂: I.a < I.b) :
-- imply
  (TaggedPartition.uniform I n h₀ h₁ h₂).delta i = (I.b - I.a) / n :=
-- proof
  TaggedPartition.uniform_delta h₀ h₁ h₂ i


-- created on 2026-10-22
-- updated on 2026-12-31
