import Lemma.List.EqDrop.LeLength
open List


@[path]
private lemma main
  [Mul α] [One α]
  {s : List α}
-- given
  (h : i ≥ s.length) :
-- imply
  (s.drop i).prod = 1 := by
-- proof
  rw [EqDrop.LeLength h]
  simp


-- created on 2026-07-22
