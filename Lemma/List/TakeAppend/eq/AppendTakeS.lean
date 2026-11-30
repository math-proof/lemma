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
  (l₁ ++ l₂).take i = l₁.take i ++ l₂.take (i - l₁.length) := by
-- proof
  apply List.take_append


-- created on 2025-10-24
-- updated on 2026-11-29
