module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Rat.Div.le.Zero.of.Le_0.Gt_0
public import Mathlib
open Rat Nat
public section


@[path]
private lemma main
  [Field α] [LinearOrder α] [IsStrictOrderedRing α]
  {x y : α}
-- given
  (h₀ : x ≤ 0)
  (h₁ : y ≥ 0) :
-- imply
  x / y ≤ 0 := by
-- proof
  have h := Eq.ou.Lt.of.Ge h₁
  obtain hy | hy := h
  ·
    aesop
  ·
    apply Div.le.Zero.of.Le_0.Gt_0 h₀ hy


-- created on 2025-05-05
-- updated on 2026-11-29
