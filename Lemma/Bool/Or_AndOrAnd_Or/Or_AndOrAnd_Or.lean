import Def.Tactic.Logic.Part4


@[path]
private lemma left
-- given
  (h₀ : p → q)
  (h₁ : r₀ ∨ ((r₁ ∧ (p ∨ r₃)) ∨ r₄) ∧ r₅) :
-- imply
  r₀ ∨ ((r₁ ∧ (q ∨ r₃)) ∨ r₄) ∧ r₅ :=
-- proof
  h₁.imp (fun hr₀ => hr₀) (fun h => ⟨h.1.imp (fun hr => ⟨hr.1, hr.2.imp h₀ id⟩) id, h.2⟩)

@[path]
private lemma main
-- given
  (h₀ : p → q)
  (h₁ : r₀ ∨ ((r₁ ∧ (r₃ ∨ p)) ∨ r₄) ∧ r₅) :
-- imply
  r₀ ∨ ((r₁ ∧ (r₃ ∨ q)) ∨ r₄) ∧ r₅ := by
-- proof
  mp [h₀] at h₁
  assumption


-- created on 2025-04-12
-- updated on 2026-12-15
