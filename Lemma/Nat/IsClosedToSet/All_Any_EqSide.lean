import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_2_1.Part7
open BoundedInterval Box
@[path]
private lemma main
  {d : ℕ}
  {B : Box d}
-- given
  (h : ∀ i, ∃ a b, B.side i = BoundedInterval.Icc a b) :
-- imply
  IsClosed B.toSet :=
-- proof
  Box.isClosed_toSet_of_Icc B h


-- created on 2026-10-22
-- updated on 2026-12-31
