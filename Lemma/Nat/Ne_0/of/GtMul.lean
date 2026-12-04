import Lemma.Nat.Gt_0.of.GtMul
open Nat


@[path]
private lemma left
  {k n m : ℕ}
-- given
  (h : n * m > k) :
-- imply
  n ≠ 0 := by
-- proof
  have := Gt_0.of.GtMul.left h
  omega

@[path]
private lemma main
  {k n m : ℕ}
-- given
  (h : n * m > k) :
-- imply
  m ≠ 0 := by
-- proof
  rw [mul_comm] at h
  apply left h


-- created on 2026-07-13
-- updated on 2026-12-04
