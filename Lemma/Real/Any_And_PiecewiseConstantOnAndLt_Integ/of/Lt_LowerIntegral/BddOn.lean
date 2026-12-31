import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Section_9_6
import Theorem.Analysis.Section_11_2.Part6
import Theorem.Analysis.Section_11_3.Part4
import Abbrev.Chapter11.Real.Partition.FunctionRealS
open Chapter11 Chapter9


/--
[gt_of_lt_lower_integral](https://github.com/teorth/analysis/blob/main/Analysis/Section_11_3.lean)
-/
@[path]
private lemma main
  {f:ℝ → ℝ}
  {I : Chapter11.BoundedInterval}
  {X:ℝ}
-- given
  (h₀ : BddOn f I)
  (h₁ : X < lower_integral f I) :
-- imply
  ∃ h, MinorizesOn h f I ∧ PiecewiseConstantOn h I ∧ X < PiecewiseConstantOn.integ h I :=
-- proof
  Chapter11.gt_of_lt_lower_integral h₀ h₁


-- created on 2026-10-22
-- updated on 2027-01-01
