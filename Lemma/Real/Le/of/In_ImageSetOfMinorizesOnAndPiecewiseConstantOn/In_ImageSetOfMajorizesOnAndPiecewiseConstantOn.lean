import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Section_9_6
import Theorem.Analysis.Section_11_2.Part6
import Theorem.Analysis.Section_11_3.Part4
import Abbrev.Chapter11.Real.Partition.FunctionRealS
open Chapter11 Chapter9


/--
[integral_bound_lower_le_upper](https://github.com/teorth/analysis/blob/main/Analysis/Section_11_3.lean)
-/
@[path]
private lemma main
  {f:ℝ → ℝ}
  {I : Chapter11.BoundedInterval}
  {a b:ℝ}
-- given
  (h₀ : a ∈ (PiecewiseConstantOn.integ · I) '' {g | MajorizesOn g f I ∧ PiecewiseConstantOn g I})
  (h₁ : b ∈ (PiecewiseConstantOn.integ · I) '' {g | MinorizesOn g f I ∧ PiecewiseConstantOn g I}) :
-- imply
  b ≤ a :=
-- proof
  Chapter11.integral_bound_lower_le_upper h₀ h₁


-- created on 2026-10-22
-- updated on 2027-01-01
