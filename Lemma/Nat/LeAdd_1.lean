module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Nat.LeAdd_1.of.Lt
public import Instance.Data.Int.Integers
open Nat
public section


@[path]
private lemma main
  {n : ℕ}
-- given
  (i : Fin n) :
-- imply
  i + 1 ≤ n := by
-- proof
  apply LeAdd_1.of.Lt
  simp


-- created on 2025-05-06
-- updated on 2026-11-29
