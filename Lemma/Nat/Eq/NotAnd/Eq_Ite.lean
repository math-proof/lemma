import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  [Decidable p]
  {q : Prop}
  {x a b : α}
-- given
  (h₀ : x =
    if p then
      a
    else
      b)
  (h₁ : q)
  (h₂ : ¬(p ∧ q)) :
-- imply
  x = b := by
-- proof
  split_ifs at h₀ with hp
  · exact (h₂ ⟨hp, h₁⟩).elim
  · exact h₀


-- created on 2025-03-21
-- updated on 2026-12-14
