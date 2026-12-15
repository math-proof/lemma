import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {p q c : Prop}
-- given
  (h₀ : p ∧ c → q)
  (h₁ : ¬p ∨ c) :
-- imply
  p → q := by
-- proof
  intro hp
  exact h₀ ⟨hp, h₁.resolve_left (not_not.mpr hp)⟩


-- created on 2023-10-03
-- updated on 2026-11-24
