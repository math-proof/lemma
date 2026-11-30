module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public section


@[path]
private lemma main
-- given
  (l₁ l₂ : List α)
  (i : ℕ) :
-- imply
  (l₁ ++ l₂).drop i = l₁.drop i ++ l₂.drop (i - l₁.length) := by
-- proof
  apply List.drop_append


-- created on 2025-10-03
-- updated on 2026-11-29
