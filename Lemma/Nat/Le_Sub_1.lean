module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Nat.Le_Sub_1.of.Lt
open Nat
public section


@[path]
private lemma main
-- given
  (i : Fin n) :
-- imply
  i ≤ n - 1 := by
-- proof
  apply Le_Sub_1.of.Lt i.isLt


-- created on 2025-05-07
-- updated on 2026-11-29
