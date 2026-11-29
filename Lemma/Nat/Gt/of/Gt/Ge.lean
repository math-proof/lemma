module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
  [Preorder α]
  {a b c : α}
-- given
  (h₀ : a > b)
  (h₁ : b ≥ c) :
-- imply
  a > c := by
-- proof
  apply lt_of_lt_of_le' h₀ h₁


-- created on 2018-05-30
-- updated on 2026-11-29
