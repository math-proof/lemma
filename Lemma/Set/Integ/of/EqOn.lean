import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Section_9_6
import Theorem.Analysis.Section_11_2.Part6
import Theorem.Analysis.Section_11_3.Part4
import Abbrev.Chapter11.Real.Partition.FunctionRealS
open Chapter11.BoundedInterval Chapter9
open Chapter11


/--
[integ_congr](https://github.com/teorth/analysis/blob/main/Analysis/Section_11_3.lean)
-/
@[path]
private lemma main
  {f g:ℝ → ℝ}
  {I: Chapter11.BoundedInterval}
-- given
  (h: Set.EqOn f g I) :
-- imply
  integ f I = integ g I :=
-- proof
  Chapter11.integ_congr h


-- created on 2026-10-22
