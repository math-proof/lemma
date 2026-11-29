module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Nat.Le.is.Lt.ou.Eq
public import Theorem.Nat.Le.of.Lt
public import Lemma.Rat.Gt0Div.of.Lt_0.Gt_0
open Nat Rat
public section


@[path]
private lemma main
  [Field α] [LinearOrder α] [IsStrictOrderedRing α]
  {x y : α}
-- given
  (h₀ : x ≤ 0)
  (h₁ : y > 0) :
-- imply
  x / y ≤ 0 := by
-- proof
  have h := Lt.ou.Eq.of.Le h₀
  obtain hx | hx := h
  ·
    apply Le.of.Lt
    apply Gt0Div.of.Lt_0.Gt_0 hx h₁
  ·
    simp_all


-- created on 2025-05-05
-- updated on 2026-11-29
