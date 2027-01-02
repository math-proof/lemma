import Syntax.Order.Sup
import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Section_9_6
import Theorem.Analysis.Section_11_2.Part6
import Theorem.Analysis.Section_11_3.Part4
import Abbrev.Chapter11.Real.Partition.FunctionRealS
import Abbrev.ExtendedReal.ExtendedReal.SetReal
open Chapter11 Chapter9


/--
[integral_bound_above](https://github.com/teorth/analysis/blob/main/Analysis/Section_11_3.lean)
-/
@[path]
private lemma main
  {f:ℝ → ℝ}
  {I : Chapter11.BoundedInterval}
-- given
  (h: BddOn f I) :
-- imply
  (sup[g | MinorizesOn g f I ∧ PiecewiseConstantOn g I]
    PiecewiseConstantOn.integ g I < ∞) :=
-- proof
  Chapter11.integral_bound_above h


-- created on 2026-10-22
-- updated on 2027-01-01
