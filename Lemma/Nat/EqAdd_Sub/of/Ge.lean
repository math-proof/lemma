module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Nat.EqAddSub.of.Ge
public import Theorem.Nat.Add
open Nat
public section


@[path]
private lemma main
  {n m : ℕ}
-- given
  (h : n ≥ m) :
-- imply
  m + (n - m) = n := by
-- proof
  rw [Nat.Add.Comm]
  apply EqAddSub.of.Ge h


-- created on 2025-05-09
-- updated on 2026-11-29
