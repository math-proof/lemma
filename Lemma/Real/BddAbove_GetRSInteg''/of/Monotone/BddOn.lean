import Syntax.Order.Sup
import Mathlib
import Initialize.Tactic.Attr.Basic
import Mathlib.Topology.Instances.Irrational
import Theorem.Analysis.Section_11_6
import Theorem.Analysis.Section_11_8.Part6
import Abbrev.Chapter11.Real.FunctionRealS.BoundedInterval.FunctionRealS
import Abbrev.Chapter11.Prop.FunctionRealS.BoundedInterval.FunctionRealS
import Abbrev.ExtendedReal.ExtendedReal.SetReal
open Chapter11.BoundedInterval Chapter9
open Chapter11


/--
[RS_integral_bound_above](https://github.com/teorth/analysis/blob/main/Analysis/Section_11_8.lean)
-/
@[path]
private lemma main
  {f:ℝ → ℝ}
  {I : Chapter11.BoundedInterval}
  {α:ℝ → ℝ}
-- given
  (h: BddOn f I)
  (hα: Monotone α) :
-- imply
  (sup[g | MinorizesOn g f I ∧ PiecewiseConstantOn g I]
    PiecewiseConstantOn.RS_integ g I α < ∞) :=
-- proof
  Chapter11.RS_integral_bound_above h hα


-- created on 2026-10-22
-- updated on 2026-12-31
