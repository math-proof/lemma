import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Section_9_6
import Theorem.Analysis.Section_11_2.Part6
import Theorem.Analysis.Section_11_3.Part4
import Abbrev.Chapter11.Real.Partition.FunctionRealS
open Chapter11 Chapter9


/--
[integ_le_lower_integral](https://github.com/teorth/analysis/blob/main/Analysis/Section_11_3.lean)
-/
@[path]
private lemma main
  {f h:ℝ → ℝ}
  {I : Chapter11.BoundedInterval}
-- given
  (h₀ : BddOn f I)
  (h₁ : MinorizesOn h f I)
  (h₂ : PiecewiseConstantOn h I) :
-- imply
  h₂.integ' ≤ lower_integral f I :=
-- proof
  Chapter11.integ_le_lower_integral h₀ h₁ h₂


-- created on 2026-10-22
-- updated on 2027-01-01
