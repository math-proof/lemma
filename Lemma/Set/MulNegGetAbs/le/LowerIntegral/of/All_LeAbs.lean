import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Section_9_6
import Theorem.Analysis.Section_11_2.Part6
import Theorem.Analysis.Section_11_3.Part4
import Abbrev.Chapter11.Real.Partition.FunctionRealS
open Chapter11.BoundedInterval Chapter9
open Chapter11


/--
[le_lower_integral](https://github.com/teorth/analysis/blob/main/Analysis/Section_11_3.lean)
-/
@[path]
private lemma main
  {f:ℝ → ℝ}
  {I: Chapter11.BoundedInterval}
  {M:ℝ}
-- given
  (h: ∀ x ∈ (I:Set ℝ), |f x| ≤ M) :
-- imply
  -M * I.length ≤ lower_integral f I :=
-- proof
  Chapter11.le_lower_integral h


-- created on 2026-10-22
