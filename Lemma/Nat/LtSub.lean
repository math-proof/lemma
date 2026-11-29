module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Nat.LtSub.of.Lt
open Nat
public section


@[path]
private lemma main
-- given
  (j : Fin n)
  (i : ℕ) :
-- imply
  j - i < n := by
-- proof
  apply LtSub.of.Lt
  apply j.isLt


-- created on 2025-06-21
-- updated on 2026-11-29
