import Def.Tactic.Logic.Part4


@[path]
private lemma left
-- given
  (h₀ : p → q)
  (h₁ : r₀ ∨ ((p ∧ r₁) ∨ r₂) ∧ r₃) :
-- imply
  r₀ ∨ ((q ∧ r₁) ∨ r₂) ∧ r₃ :=
-- proof
  Or.elim h₁ (fun hr₀ => Or.inl hr₀) (fun h => Or.inr ⟨Or.elim h.1 (fun hpr => Or.inl ⟨h₀ hpr.1, hpr.2⟩) (fun hr₂ => Or.inr hr₂), h.2⟩)

@[path]
private lemma main
-- given
  (h₀ : p → q)
  (h₁ : r₀ ∨ (r₁ ∧ p ∨ r₂) ∧ r₃) :
-- imply
  r₀ ∨ (r₁ ∧ q ∨ r₂) ∧ r₃ := by
-- proof
  mp [h₀] at h₁
  exact h₁


-- created on 2025-04-12
-- updated on 2026-12-15
