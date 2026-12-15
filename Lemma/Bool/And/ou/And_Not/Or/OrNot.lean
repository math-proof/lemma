import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {R : α → β → Prop}
  {x : α}
  {a b : β}
-- given
  (h₀ : ¬p ∨ R x a)
  (h₁ : p ∨ R x b) :
-- imply
  R x a ∧ p ∨ R x b ∧ ¬p := by
-- proof
  if hp : p then
    exact Or.inl ⟨h₀.resolve_left (fun hnp => hnp hp), hp⟩
  else
    exact Or.inr ⟨h₁.resolve_left (fun hp' => hp hp'), hp⟩


-- created on 2025-01-12
-- updated on 2026-12-15
