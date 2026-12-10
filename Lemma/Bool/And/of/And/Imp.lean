module
public import Initialize.Tactic.Attr.Basic


@[path]
private lemma left
-- given
  (h₀ : p → q)
  (h₁ : p ∧ r) :
-- imply
  q ∧ r := by
-- proof
  let ⟨hp, hr⟩ := h₁
  exact ⟨h₀ hp, hr⟩

@[path]
private lemma main
-- given
  (h₀ : p → q)
  (h₁ : r ∧ p) :
-- imply
  r ∧ q := by
-- proof
  let ⟨hr, hp⟩ := h₁
  exact ⟨hr, h₀ hp⟩


-- created on 2025-04-12
-- updated on 2026-12-10
