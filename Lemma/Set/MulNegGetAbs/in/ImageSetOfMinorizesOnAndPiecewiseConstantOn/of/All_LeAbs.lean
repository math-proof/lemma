import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Section_9_6
import Theorem.Analysis.Section_11_2.Part6
import Theorem.Analysis.Section_11_3.Part4
import Abbrev.Chapter11.Real.Partition.FunctionRealS
open Chapter11.BoundedInterval Chapter9
open Chapter11


/--
[integral_bound_lower_of_bounded](https://github.com/teorth/analysis/blob/main/Analysis/Section_11_3.lean)
-/
@[path]
private lemma main
  {f:ℝ → ℝ}
  {M:ℝ}
  {I: Chapter11.BoundedInterval}
-- given
  (h: ∀ x ∈ (I:Set ℝ), |f x| ≤ M) :
-- imply
  -M * I.length ∈ (PiecewiseConstantOn.integ · I) '' {g | MinorizesOn g f I ∧ PiecewiseConstantOn g I} :=
-- proof
  Chapter11.integral_bound_lower_of_bounded h


-- created on 2026-10-22
