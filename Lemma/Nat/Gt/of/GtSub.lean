module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Nat.Gt_0.of.Gt
public import Lemma.Nat.Sub.gt.Zero.is.Gt
open Nat
public section


@[path]
private lemma main
  {a b c : ℕ}
-- given
  (h : a - b > c) :
-- imply
  a > b := by
-- proof
  have h := Gt_0.of.Gt h
  apply Gt.of.Sub.gt.Zero h


-- created on 2025-05-04
-- updated on 2026-11-29
