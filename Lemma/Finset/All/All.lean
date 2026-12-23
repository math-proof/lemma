import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {n : ℕ}
  {p : ℕ → Prop}
-- given
  (h₀ : ∀ i < n, p i)
  (a : ℕ) :
-- imply
  ∀ i ∈ Finset.Ico a n, p i := by
-- proof
  intro i hi
  rw [Finset.mem_Ico] at hi
  exact h₀ i hi.2


-- created on 2025-04-26
