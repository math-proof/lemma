import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_1_3
open BoundedInterval TaggedPartition
@[path]
private lemma main
  {I: BoundedInterval}
  {δ : ℝ}
-- given
  (h₀: I = Icc I.a I.b)
  (h₁: I.a < I.b)
  (h₂ : δ > 0) :
-- imply
  ∃ (n : ℕ) (P : TaggedPartition I n), P.norm ≤ δ :=
-- proof
  TaggedPartition.exists_norm_le I h₀ h₁ δ h₂


-- created on 2026-10-22
-- updated on 2026-12-31
