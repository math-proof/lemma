import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {p₀ q₀ p₁ q₁ : Prop}
-- given
  (h₀ : ¬p₀ ∨ ¬p₁)
  (h₁ : p₀ ∧ q₀ ∨ p₁ ∧ q₁) :
-- imply
  (p₀ → q₀) ∧ (p₁ → q₁) := by
-- proof
  constructor
  ·
    intro hp₀
    exact (h₁.resolve_right (fun h => h₀.resolve_left (not_not.mpr hp₀) h.1)).2
  ·
    intro hp₁
    exact (h₁.resolve_left (fun h => h₀.resolve_right (not_not.mpr hp₁) h.1)).2


-- created on 2022-04-01
-- updated on 2026-12-14
