import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {n : ℕ}
  {x xb : ℕ → ℝ}
-- given
  (h : ∀ n, xb n = (∑ k < n, x k) / n) :
-- imply
  xb (n + 1) - xb n = (x n - xb n) / (n + 1) := by
-- proof
  try simp only [Nat.Iio_eq_range] at *
  rw [h (n + 1), h n, Finset.sum_range_succ]
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp
  ·
    have hn' : (n : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring


-- created on 2023-11-06
