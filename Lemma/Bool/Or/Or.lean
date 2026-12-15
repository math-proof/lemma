module
public import Initialize.Tactic.Attr.Basic


@[path]
private lemma left
-- given
  (h₀ : p → q)
  (h₁ : p ∨ r) :
-- imply
  q ∨ r :=
-- proof
  Or.elim h₁ (fun hp => Or.inl (h₀ hp)) (fun hr => Or.inr hr)

@[path]
private lemma main
-- given
  (h₀ : p → q)
  (h₁ : r ∨ p) :
-- imply
  r ∨ q :=
-- proof
  Or.elim h₁ (fun hr => Or.inl hr) (fun hp => Or.inr (h₀ hp))


-- created on 2025-04-11
-- updated on 2026-12-10
