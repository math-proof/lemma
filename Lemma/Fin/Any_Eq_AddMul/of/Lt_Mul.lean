module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Nat.Any_EqAddMul.of.Lt_Mul
public import Mathlib
open Nat
public section


@[path]
private lemma main
  {m n : ℕ}
-- given
  (h : t < m * n) :
-- imply
  ∃ (i : Fin m) (j : Fin n), t = i * n + j := by
-- proof
  have := Any_EqAddMul.of.Lt_Mul h
  aesop


-- created on 2025-12-01
-- updated on 2026-11-29
