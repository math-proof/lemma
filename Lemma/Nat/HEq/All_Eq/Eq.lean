import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {f : α → β}
  {g : α' → β}
  -- given
  (h₀ : α = α')
  (h₁ : ∀ a : α, f a = g (cast h₀ a)) :
-- imply
  f ≍ g := by
-- proof
  have := h₁
  aesop


-- created on 2025-07-15
-- updated on 2026-12-14
