module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Nat.MulMul.eq.Mul_Mul
public import Theorem.Rat.Div.eq.Mul_Inv
open Nat Rat
public section


@[path]
private lemma main
  [DivisionSemiring α]
  {n d a : α}
-- given
  (h : a ≠ 0) :
-- imply
  n * a / (d * a) = n / d := by
-- proof
  rw [Div.eq.Mul_Inv, mul_inv_rev, MulMul.eq.Mul_Mul]
  conv_lhs => arg 2; rw [← mul_assoc]
  rw [mul_inv_cancel₀ h, one_mul]
  rw [Div.eq.Mul_Inv]

@[path]
private lemma left
  [Semifield α]
  {a n d : α}
-- given
  (h : a ≠ 0) :
-- imply
  a * n / (a * d) = n / d := by
-- proof
  repeat rw [Mul.comm (a := a)]
  apply main h


-- created on 2025-04-06
-- updated on 2026-11-30
