import Lemma.List.LengthInsertIdx.eq.Add_Length_1.of.GeLength
open List Nat


@[path]
private lemma main
  {s : List α}
-- given
  (h : s.length ≥ i)
  (a : α) :
-- imply
  0 < (s.insertIdx i a).length := by
-- proof
  rw [LengthInsertIdx.eq.Add_Length_1.of.GeLength h]
  grind


-- created on 2026-07-13
-- updated on 2027-01-01
