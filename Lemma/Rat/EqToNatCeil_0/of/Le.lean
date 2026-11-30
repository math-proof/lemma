module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Nat.OfNat.eq.Cast
public import Lemma.Nat.LeCoeS.is.Le
public import Theorem.Int.Ge0Sub.is.Le
public import Lemma.Rat.Div.le.Zero.of.Le_0.Ge_0
public import Lemma.Nat.LeCeil.is.Le
public import Lemma.Int.EqToNat_0.of.Le_0
open Int Nat Rat
public section


@[path]
private lemma main
  [Field α] [LinearOrder α] [IsStrictOrderedRing α]
  [FloorRing α]
  {a b d : ℕ}
-- given
  (h : a ≤ b) :
-- imply
  ⌈(a - b : α) / d⌉.toNat = 0 := by
-- proof
  have h := LeCoeS.of.Le (R := α) h
  have h := Ge0Sub.of.Le h
  have h_Ge_0 : (d : α) ≥ 0 := by simp
  have h_Le := Div.le.Zero.of.Le_0.Ge_0 h h_Ge_0
  apply EqToNat_0.of.Le_0
  apply Nat.LeCeil.of.Le
  rwa [OfNat.eq.Cast] at h_Le


-- created on 2025-05-05
-- updated on 2026-11-29
