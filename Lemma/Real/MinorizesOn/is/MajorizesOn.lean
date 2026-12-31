import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Section_9_6
import Theorem.Analysis.Section_11_2.Part6
import Theorem.Analysis.Section_11_3.Part4
import Abbrev.Chapter11.Real.Partition.FunctionRealS
open Chapter11 Chapter9


/--
[MinorizesOn.iff](https://github.com/teorth/analysis/blob/main/Analysis/Section_11_3.lean)
-/
@[path]
private lemma main
  {g f:ℝ → ℝ}
  {I : Chapter11.BoundedInterval} :
-- imply
  MinorizesOn g f I ↔ MajorizesOn f g I :=
-- proof
  Chapter11.MinorizesOn.iff g f I


-- created on 2026-10-22
-- updated on 2027-01-01
