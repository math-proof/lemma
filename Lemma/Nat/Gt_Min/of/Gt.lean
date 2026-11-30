module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Nat.LeMin
public import Lemma.Nat.Gt.of.Gt.Ge
open Nat
public section


@[path]
private lemma main
  [LinearOrder α]
-- given
  (h : c > a)
  (b : α) :
-- imply
  c > a ⊓ b := by
-- proof
  have := LeMin.left a b
  apply Gt.of.Gt.Ge h this


-- created on 2025-05-14
-- updated on 2026-11-29
