module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Nat.LeAdd_1.of.Lt
open Nat
public section


@[path]
private lemma main
  [IntegerRing Z]
  {x : Z}
-- given
  (h : x > 0) :
-- imply
  x ≥ 1 := by
-- proof
  have := IntegerRing.succ_le_of_lt h
  simp_all


-- created on 2025-05-24
-- updated on 2026-11-29
