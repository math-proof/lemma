import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_2_1.Part14
open BoundedInterval Box Box.IsDyadic
@[path]
private lemma main
  {d : ℕ}
  {B : Box d}
-- given
  (h₀ : B.IsDyadic) :
-- imply
  ∀ i, ∃ a b, B.side i = BoundedInterval.Icc a b :=
-- proof
  Box.IsDyadic.all_sides_Icc h₀


-- created on 2026-10-22
-- updated on 2027-01-01
