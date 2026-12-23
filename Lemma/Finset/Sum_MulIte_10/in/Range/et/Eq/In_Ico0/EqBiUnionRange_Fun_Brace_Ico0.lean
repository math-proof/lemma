import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {n : ℕ}
  {x : ℕ → ℤ}
  {j : ℤ}
-- given
  (h₀ : (Finset.range n).biUnion (fun k => {x k}) = Finset.Ico 0 (n : ℤ))
  (h₁ : j ∈ Finset.Ico 0 (n : ℤ)) :
-- imply
  (∑ k < n, (if x k = j then 1 else 0) * k) ∈ Finset.range n ∧ x (∑ k < n, (if x k = j then 1 else 0) * k) = j := by
-- proof
  rw [Finset.biUnion_singleton] at h₀
  have hinj : Set.InjOn x (Finset.range n) := Finset.card_image_iff.mp (by rw [h₀]; simp)
  obtain ⟨k0, hk0, hxk⟩ : ∃ k0 < n, x k0 = j := by
    rw [← h₀] at h₁
    simpa using h₁
  have hs : ∑ k < n, (if x k = j then 1 else 0) * k = k0 := by
    rw [Finset.sum_eq_single k0]
    · simp [hxk]
    ·
      intro b hb hne
      try simp only [Nat.Iio_eq_range, ← Finset.mem_range] at *
      rw [ite_eq_right (fun e => hne (hinj hb hk0 (e.trans hxk.symm)))]
      simp
    ·
      intro h'
      try simp only [Nat.Iio_eq_range, ← Finset.mem_range] at *
      exact absurd hk0 h'
  try simp only [Nat.Iio_eq_range, ← Finset.mem_range] at *
  rw [hs]
  exact ⟨hk0, hxk⟩


-- created on 2020-07-22
