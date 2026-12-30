import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {n : ℕ}
  {f g : ℕ → ℝ}
-- given
  (h₀ : n > 0)
  (h : ∀ i, f i > g i) :
-- imply
  ∑ i < (n + 1), n * f i > ∑ i < (n + 1), n * g i :=
-- proof
  Finset.sum_lt_sum_of_nonempty ⟨0, by simp⟩ fun i _ => mul_lt_mul_of_pos_left (h i) (by exact_mod_cast h₀)


-- created on 2019-07-25
