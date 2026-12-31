import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Section_9_6
import Theorem.Analysis.Section_11_2.Part6
import Theorem.Analysis.Section_11_3.Part4
import Abbrev.Chapter11.Real.Partition.FunctionRealS
open Chapter11 Chapter9


/--
[lt_of_gt_upper_integral](https://github.com/teorth/analysis/blob/main/Analysis/Section_11_3.lean)
-/
@[path]
private lemma main
  {f:ℝ → ℝ}
  {I : Chapter11.BoundedInterval}
  {X:ℝ}
-- given
  (h₀ : BddOn f I)
  (h₁ : upper_integral f I < X ) :
-- imply
  ∃ g, MajorizesOn g f I ∧ PiecewiseConstantOn g I ∧ PiecewiseConstantOn.integ g I < X :=
-- proof
  Chapter11.lt_of_gt_upper_integral h₀ h₁


-- created on 2026-10-22
-- updated on 2027-01-01
