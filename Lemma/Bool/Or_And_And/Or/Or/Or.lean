import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {p q r c : Prop}
-- given
  (h₀ : p ∨ c)
  (h₁ : q ∨ c)
  (h₂ : r ∨ c) :
-- imply
  c ∨ p ∧ q ∧ r := by
-- proof
  if hc : c then
    exact Or.inl hc
  else
    exact Or.inr ⟨h₀.resolve_right hc, h₁.resolve_right hc, h₂.resolve_right hc⟩


-- created on 2021-09-09
