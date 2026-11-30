module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Rat.EqMulDiv.of.Ne_0
public import Theorem.Nat.Mul
open Nat Rat
public section


@[path]
private lemma main
  [CommGroupWithZero α]
-- given
  (h : a ≠ 0)
  (b : α) :
-- imply
  a * (b / a) = b := by
-- proof
  rw [Mul.comm]
  apply EqMulDiv.of.Ne_0 h


-- created on 2025-04-02
-- updated on 2026-11-29
