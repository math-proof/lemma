module
public import Initialize.Tactic.Attr.Basic
public import Mathlib.Order.Basic
public section


@[path]
private lemma main
  [Preorder α]
  {a b c : α}
-- given
  (h₀ : a ≥ b)
  (h₁ : b > c) :
-- imply
  a > c := by
-- proof
  apply lt_of_le_of_lt' h₀ h₁


-- created on 2018-03-13
-- updated on 2026-11-29
