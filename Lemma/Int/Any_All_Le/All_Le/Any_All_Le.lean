import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {f g : ℕ → ℤ}
-- given
  (h₀ : ∃ N, ∀ n ≥ N, f n ≤ g N)
  (h₁ : ∀ N, ∀ n < N, f n ≤ g N) :
-- imply
  ∃ N, ∀ n, f n ≤ g N := by
-- proof
  obtain ⟨N, hN⟩ := h₀
  refine ⟨N, fun n => ?_⟩
  if hn : n < N then
    exact h₁ N n hn
  else
    exact hN n (Nat.le_of_not_lt hn)


-- created on 2019-02-23
-- updated on 2026-12-13
