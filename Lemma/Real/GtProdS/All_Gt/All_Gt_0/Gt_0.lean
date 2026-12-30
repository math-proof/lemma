import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {n : ℕ}
  {f g : ℕ → ℝ}
-- given
  (h₀ : n > 0)
  (h_g : ∀ i, g i > 0)
  (h : ∀ i < n, f i > g i) :
-- imply
  ∏ i < n, f i > ∏ i < n, g i := by
-- proof
  try simp only [Nat.Iio_eq_range] at *
  exact Finset.prod_lt_prod_of_nonempty₀ (fun i _ => h_g i) (fun i hi => h i (Finset.mem_range.mp hi)) (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp h₀))


-- created on 2019-01-20
