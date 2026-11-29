module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Nat.Mul_Add.eq.AddMulS
open Nat
public section


@[path]
private lemma main
  [Semiring α]
  {k d : α} :
-- imply
  d * k + d = d * (k + 1) := by
-- proof
  rw [Mul_Add.eq.AddMulS]
  simp


-- created on 2025-05-06
-- updated on 2026-11-29
