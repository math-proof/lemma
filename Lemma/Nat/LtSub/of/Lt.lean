module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Nat.Le_Sub.is.LeAdd.of.Le
public import Lemma.Nat.Sub.eq.Zero.of.Lt
open Nat
public section


@[path]
private lemma main
  {j n : ℕ}
-- given
  (h : j < n)
  (i : ℕ):
-- imply
  j - i < n := by
-- proof
  exact Nat.lt_of_le_of_lt (Nat.sub_le j i) h


-- created on 2025-06-21
-- updated on 2026-11-29
