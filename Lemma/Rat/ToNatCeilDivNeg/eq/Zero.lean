module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Int.LeCeil.is.Le
public import Lemma.Rat.Div.ge.Zero.of.Ge_0.Ge_0
public import Lemma.Rat.DivNeg.eq.NegDiv
open Rat Int
public section


@[path]
private lemma main
  [Field α] [LinearOrder α] [IsStrictOrderedRing α]
  [FloorRing α]
  {n d : ℕ} :
-- imply
  ⌈(-n : α) / d⌉.toNat = 0 := by
-- proof
  simp
  apply LeCeil.of.Le
  simp
  rw [DivNeg.eq.NegDiv]
  have h_Ge_n := Nat.cast_nonneg (α := α) n
  have h_Ge_d := Nat.cast_nonneg (α := α) d
  have := Div.ge.Zero.of.Ge_0.Ge_0 h_Ge_n h_Ge_d
  linarith [this]


-- created on 2025-05-05
-- updated on 2026-11-29
