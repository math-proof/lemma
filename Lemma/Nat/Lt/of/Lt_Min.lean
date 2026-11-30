module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Nat.LeMin
public import Lemma.Nat.Lt.of.Lt.Le
open Nat
public section


@[path]
private lemma main
  [LinearOrder α]
  {a b : α}
-- given
  (h : x < a ⊓ b) :
-- imply
  x < b := by
-- proof
  have h_le := LeMin a b
  apply Lt.of.Lt.Le h h_le


-- created on 2020-01-11
-- updated on 2026-11-29
