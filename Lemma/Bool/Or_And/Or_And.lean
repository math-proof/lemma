import Def.Tactic.Logic.Part4


@[path]
private lemma left
-- given
  (h₀ : p → q)
  (h₁ : r' ∨ p ∧ r) :
-- imply
  r' ∨ q ∧ r :=
-- proof
  Or.elim h₁ (fun hr => Or.inl hr) (fun hp => Or.inr ⟨h₀ hp.1, hp.2⟩)

@[path]
private lemma main
-- given
  (h₀ : p → q)
  (h₁ : r' ∨ r ∧ p) :
-- imply
  r' ∨ r ∧ q := by
-- proof
  mp [h₀] at h₁
  assumption


-- created on 2025-04-12
-- updated on 2026-12-15
