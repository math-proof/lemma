import Syntax.Order.Sup
import Mathlib
import Initialize.Tactic.Attr.Basic
import Abbrev.Analysis.Section_11_8.Part7
open Chapter11.BoundedInterval Chapter9
open Chapter11


/--
[RS_integral_bound_above](https://github.com/teorth/analysis/blob/main/Analysis/Section_11_8.lean)
-/
@[path]
private lemma main
  {f:ℝ → ℝ}
  {I: BoundedInterval}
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
