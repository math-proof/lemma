import Initialize.Tactic.Attr.Basic
import Mathlib
open Nat


@[path]
private lemma left
  {k n m : ℕ}
-- given
  (h : k < n * m) :
-- imply
  k / n < m :=
-- proof
  Nat.div_lt_of_lt_mul h

@[path]
private lemma main
  {k n m : ℕ}
-- given
  (h : k < m * n) :
-- imply
  k / n < m := by
-- proof
  rw [mul_comm] at h
  apply left h


-- created on 2025-05-29
-- updated on 2026-12-04
