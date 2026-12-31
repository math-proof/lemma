import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_2_1.Part7
open BoundedInterval Box


/--
[diameter_of_empty](https://github.com/teorth/analysis/blob/main/Analysis/MeasureTheory/Section_1_2_1.lean)
-/
@[path]
private lemma main
  {d:ℕ}
  {B: Box d}
-- given
  (h: B.toSet = ∅) :
-- imply
  B.diameter = 0 :=
-- proof
  Box.diameter_of_empty B h


-- created on 2026-10-22
-- updated on 2027-01-01
