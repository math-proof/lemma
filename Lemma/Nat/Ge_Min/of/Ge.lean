module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Nat.LeMin
public import Theorem.Nat.Ge.of.Ge.Ge
open Nat
public section


@[path]
private lemma main
  [LinearOrder α]
-- given
  (h : c ≥ a)
  (b : α) :
-- imply
  c ≥ a ⊓ b := by
-- proof
  have := LeMin.left a b
  apply Ge.of.Ge.Ge h this


-- created on 2025-05-14
-- updated on 2026-11-29
