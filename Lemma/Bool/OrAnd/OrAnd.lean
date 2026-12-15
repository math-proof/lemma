import Def.Tactic.Logic.Part4


@[path]
private lemma left
-- given
  (h₀ : p → q)
  (h₁ : p ∧ r ∨ r') :
-- imply
  q ∧ r ∨ r' :=
-- proof
  h₁.imp (fun hp => ⟨h₀ hp.1, hp.2⟩) (fun hr => hr)

@[path]
private lemma main
-- given
  (h₀ : p → q)
  (h₁ : r ∧ p ∨ r') :
-- imply
  r ∧ q ∨ r' := by
-- proof
  mp [h₀] at h₁
  assumption


-- created on 2025-04-12
-- updated on 2026-12-15
