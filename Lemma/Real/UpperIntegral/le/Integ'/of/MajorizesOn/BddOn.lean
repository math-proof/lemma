import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Section_9_6
import Theorem.Analysis.Section_11_2.Part6
import Theorem.Analysis.Section_11_3.Part4
import Abbrev.Chapter11.Real.Partition.FunctionRealS
open Chapter11 Chapter9


/--
[upper_integral_le_integ](https://github.com/teorth/analysis/blob/main/Analysis/Section_11_3.lean)
-/
@[path]
private lemma main
  {f g:ℝ → ℝ}
  {I : Chapter11.BoundedInterval}
-- given
  (h₀ : BddOn f I)
  (h₁ : MajorizesOn g f I)
  (h₂ : PiecewiseConstantOn g I) :
-- imply
  upper_integral f I ≤ h₂.integ' :=
-- proof
  Chapter11.upper_integral_le_integ h₀ h₁ h₂


-- created on 2026-10-22
-- updated on 2027-01-01
