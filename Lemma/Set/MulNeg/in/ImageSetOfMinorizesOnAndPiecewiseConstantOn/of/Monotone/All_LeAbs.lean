import Mathlib
import Initialize.Tactic.Attr.Basic
import Mathlib.Topology.Instances.Irrational
import Theorem.Analysis.Section_11_6
import Theorem.Analysis.Section_11_8.Part6
import Abbrev.Chapter11.Real.FunctionRealS.BoundedInterval.FunctionRealS
import Abbrev.Chapter11.Prop.FunctionRealS.BoundedInterval.FunctionRealS
open Chapter11.BoundedInterval Chapter9
open Chapter11


/--
[RS_integral_bound_lower_of_bounded](https://github.com/teorth/analysis/blob/main/Analysis/Section_11_8.lean)
-/
@[path]
private lemma main
  {f:ℝ → ℝ}
  {M:ℝ}
  {I: Chapter11.BoundedInterval}
  {α:ℝ → ℝ}
-- given
  (h: ∀ x ∈ (I:Set ℝ), |f x| ≤ M)
  (hα:Monotone α) :
-- imply
  -M * α[I]ₗ ∈ (PiecewiseConstantOn.RS_integ · I α) '' {g | MinorizesOn g f I ∧ PiecewiseConstantOn g I} :=
-- proof
  Chapter11.RS_integral_bound_lower_of_bounded h hα


-- created on 2026-10-22
