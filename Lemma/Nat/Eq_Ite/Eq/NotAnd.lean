import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  [Decidable p]
  {q : Prop}
  {x a b : α}
-- given
  (h₀ : q)
  (h₁ : ¬(p ∧ q))
  (h₂ : x = b) :
-- imply
  x =
    if p then
      a
    else
      b := by
-- proof
  split_ifs with h
  ·
    exact (h₁ ⟨h, h₀⟩).elim
  ·
    exact h₂


-- created on 2025-03-21
