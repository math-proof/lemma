module
public import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {f : α → β}
  {g : α' → β'}
-- given
  (h₀ : α = α')
  (h₁ : β = β')
  (h₂ : ∀ a : α, f a = cast h₁.symm (g (cast h₀ a))) :
-- imply
  f ≍ g := by
-- proof
  have := h₂
  aesop


-- created on 2025-07-16
-- updated on 2026-12-14
