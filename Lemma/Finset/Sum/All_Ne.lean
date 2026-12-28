import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  [DecidableEq α] [AddCommMonoid β]
  {n : ℕ}
  {a : ℕ → α}
  {f : α → β}
-- given
  (h : ∀ i < n, ∀ j < i, a i ≠ a j) :
-- imply
  ∑ x ∈ (Finset.range n).image a, f x = ∑ i < n, f (a i) := by
-- proof
  try simp only [Nat.Iio_eq_range, ← Finset.mem_range] at *
  apply Finset.sum_image
  intro i hi j hj e
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  obtain hij | hij | hij := lt_trichotomy i j
  ·
    exact absurd e.symm (h j (Finset.mem_range.mpr hj) i (Finset.mem_range.mpr hij))
  ·
    exact hij
  ·
    exact absurd e (h i (Finset.mem_range.mpr hi) j (Finset.mem_range.mpr hij))


-- created on 2026-12-28
