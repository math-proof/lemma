module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Nat.EqAdd_Sub.of.Ge
public import Theorem.Nat.Ge.of.Gt
open Nat
public section


@[path]
private lemma main
  {n m : ℕ}
-- given
  (h : n > m) :
-- imply
  m + (n - m) = n := by
-- proof
  apply EqAdd_Sub.of.Ge
  apply Ge.of.Gt h


-- created on 2025-06-21
-- updated on 2026-11-29
