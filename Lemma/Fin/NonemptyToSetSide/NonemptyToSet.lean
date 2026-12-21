import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_1_1.Part11
open BoundedInterval Box


/--
[Box.side_nonempty_of_nonempty](https://github.com/teorth/analysis/blob/main/Analysis/MeasureTheory/Section_1_1_1.lean)
-/
@[path]
private lemma main
  {d : ℕ}
  {B : Box d}
  {i : Fin d}
-- given
  (h : B.toSet.Nonempty) :
-- imply
  (B.side i).toSet.Nonempty :=
-- proof
  B.side_nonempty_of_nonempty h i


-- created on 2026-10-22
-- updated on 2026-12-21
