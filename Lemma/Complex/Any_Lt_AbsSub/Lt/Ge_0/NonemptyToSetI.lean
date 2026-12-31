import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_2_1.Part7
open BoundedInterval Box Box.BoundedInterval
@[path]
private lemma main
  {I : BoundedInterval}
  {t : ℝ}
-- given
  (h_nonempty : I.toSet.Nonempty)
  (h₀ : t ≥ 0)
  (h₁ : t < |I|ₗ) :
-- imply
  ∃ x ∈ I.toSet, ∃ y ∈ I.toSet, t < |x - y| :=
-- proof
  Box.BoundedInterval.exists_points_with_diff h_nonempty h₀ h₁


-- created on 2026-10-22
-- updated on 2026-12-31
