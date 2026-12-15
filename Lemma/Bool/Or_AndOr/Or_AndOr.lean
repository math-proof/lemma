import Def.Tactic.Logic.Part4


@[path]
private lemma left
-- given
  (h₀ : p → q)
  (h₁ : r' ∨ (p ∨ r) ∧ r'') :
-- imply
  r' ∨ (q ∨ r) ∧ r'' :=
-- proof
  h₁.imp (fun hr => hr) (fun hpr => ⟨hpr.1.imp h₀ id, hpr.2⟩)

@[path]
private lemma main
-- given
  (h₀ : p → q)
  (h₁ : r' ∨ (r ∨ p) ∧ r'') :
-- imply
  r' ∨ (r ∨ q) ∧ r'' := by
-- proof
  mp [h₀] at h₁
  assumption


-- created on 2025-04-12
-- updated on 2026-12-15
