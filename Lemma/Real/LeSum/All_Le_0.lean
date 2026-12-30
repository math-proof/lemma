import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {n : ℕ}
  {h : ℕ → ℝ}
-- given
  (h₀ : ∀ k < n, h k ≤ 0) :
-- imply
  ∑ k < n, h k ≤ 0 := by
-- proof
  try simp only [Nat.Iio_eq_range] at *
  exact Finset.sum_nonpos (fun k hk => h₀ k (Finset.mem_range.mp hk))


-- created on 2019-12-06

-- of-removal: relocated from Finset/Le_0/Sum/of/Le_0.lean (canonical section Real).
-- @py 2019 proof body untouched. literal-comparison on conclusion (∑ … ≤ 0) NOT applied to avoid a path-changing hop-2 on an @py lemma (kept All_Le_0).
