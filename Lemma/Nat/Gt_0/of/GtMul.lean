import Lemma.Nat.Gt_0.of.Gt
import Lemma.Nat.Gt_0.of.Lt0Mul
open Nat


@[path]
private lemma left
  {k n m : ℕ}
-- given
  (h : n * m > k) :
-- imply
  n > 0 :=
-- proof
  (Gt_0.of.Lt0Mul.left ∘ Gt_0.of.Gt) h

@[path]
private lemma main
  {k n m : ℕ}
-- given
  (h : n * m > k) :
-- imply
  m > 0 := by
-- proof
  rw [mul_comm] at h
  apply left h


-- created on 2025-05-29
-- updated on 2026-12-04
