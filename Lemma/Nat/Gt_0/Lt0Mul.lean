module
public import Lemma.Nat.Ne_0.of.Lt0Mul
public import Lemma.Nat.Gt_0.of.Ne_0
open Nat


@[path]
private lemma left
  {a b : ℕ}
-- given
  (h : 0 < a * b) :
-- imply
  a > 0 := by
-- proof
  have := Ne_0.of.Lt0Mul.left h
  apply Gt_0.of.Ne_0 this

@[path]
private lemma main
  {a b : ℕ}
-- given
  (h : 0 < a * b) :
-- imply
  b > 0 := by
-- proof
  have := Ne_0.of.Lt0Mul h
  apply Gt_0.of.Ne_0 this


-- created on 2025-06-13
-- updated on 2026-12-10
