module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
  [MulZeroClass α]
  [Preorder α]
  [MulPosStrictMono α]
  {x y : α}
-- given
  (h₀ : x < 0)
  (h₁ : y > 0) :
-- imply
  x * y < 0 := by
-- proof
  apply mul_neg_of_neg_of_pos h₀ h₁


-- created on 2025-03-23
-- updated on 2026-11-29
