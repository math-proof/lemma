import Lemma.List.EqSwap.LeLength
open List


@[path]
private lemma main
  {s : List α}
  {i : ℕ}
-- given
  (h : s.length ≤ i ∨ s.length ≤ j) :
-- imply
  s.swap i j = s := by
-- proof
  obtain h_i | h_j := h
  ·
    rw [EqSwap.LeLength.left h_i]
  ·
    rw [EqSwap.LeLength h_j]


-- created on 2026-07-03
