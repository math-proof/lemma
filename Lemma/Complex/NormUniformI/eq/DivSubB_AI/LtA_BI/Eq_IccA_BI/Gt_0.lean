import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_1_3
open BoundedInterval TaggedPartition
@[path]
private lemma main
  {I: BoundedInterval}
  {n: ℕ}
-- given
  (h₀: n > 0)
  (h₁: I = Icc I.a I.b)
  (h₂: I.a < I.b) :
-- imply
  (TaggedPartition.uniform I n h₀ h₁ h₂).norm = (I.b - I.a) / n :=
-- proof
  TaggedPartition.uniform_norm I n h₀ h₁ h₂


-- created on 2026-10-22
-- updated on 2026-12-31
