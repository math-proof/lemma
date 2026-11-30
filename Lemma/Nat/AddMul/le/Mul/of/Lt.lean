module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Nat.AddMul.eq.Mul_Add_1
public import Lemma.Nat.LeMulS.of.Ge_0.Le
open Nat
public section


@[path]
private lemma main
  {i n : ℕ}
-- given
  (h : i < n) 
  (m : ℕ):
-- imply
  m * i + m ≤ m * n := by
-- proof
  rw [AddMul.eq.Mul_Add_1]
  apply LeMulS.of.Ge_0.Le (by simp) (by linarith)


-- created on 2025-05-31
-- updated on 2026-11-29
