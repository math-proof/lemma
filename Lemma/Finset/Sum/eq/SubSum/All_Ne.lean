import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  [DecidableEq α] [AddCommGroup β]
  {n : ℕ}
  {y : α}
  {x : ℕ → α}
  {f : α → β}
-- given
  (h : ∀ i < n, y ≠ x i) :
-- imply
  ∑ t ∈ (Finset.range n).image x, f t = ∑ t ∈ (Finset.range n).image x ∪ {y}, f t - f y := by
-- proof
  try simp only [← Finset.mem_range] at *
  have hy : y ∉ (Finset.range n).image x := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro i hi e
    exact h i hi e.symm
  rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr hy), Finset.sum_singleton, add_sub_cancel_right]


-- created on 2019-02-04
