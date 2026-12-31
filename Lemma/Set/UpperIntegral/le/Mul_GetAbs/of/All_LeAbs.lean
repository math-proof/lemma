import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Section_9_6
import Theorem.Analysis.Section_11_2.Part6
import Theorem.Analysis.Section_11_3.Part4
import Abbrev.Chapter11.Real.Partition.FunctionRealS
open Chapter11.BoundedInterval Chapter9
open Chapter11


/--
[upper_integral_le](https://github.com/teorth/analysis/blob/main/Analysis/Section_11_3.lean)
-/
@[path]
private lemma main
  {f:ℝ → ℝ}
  {I: Chapter11.BoundedInterval}
  {M:ℝ}
-- given
  (h: ∀ x ∈ (I:Set ℝ), |f x| ≤ M) :
-- imply
  upper_integral f I ≤ M * I.length :=
-- proof
  Chapter11.upper_integral_le h


-- created on 2026-10-22
