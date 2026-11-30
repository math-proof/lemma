module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Nat.Le_Sub_1
public import Theorem.Nat.Lt.is.Le.Ne
open Nat
public section


@[path]
private lemma main
  {i : Fin n}
-- given
  (h : i.val ≠ n - 1) :
-- imply
  i.val < n - 1 := by
-- proof
  have := Le_Sub_1 i
  apply Lt.of.Le.Ne this h


-- created on 2025-06-18
-- updated on 2026-11-29
