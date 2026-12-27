import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {n : ℕ}
  {x : ℕ → ℝ}
  {a : ℝ}
-- given
  (h₀ : ∑ i < (n + 1), x i = a)
  (h₁ : x n ≥ a)
  (h₂ : ∀ i, x i ≥ 0) :
-- imply
  x n = a ∧ ∀ i < n, x i = 0 := by
-- proof
  rw [Nat.Iio_eq_range, Finset.sum_range_succ] at h₀
  simp only [← Nat.Iio_eq_range] at h₀
  have hS : ∑ i < n, x i ≥ 0 := Finset.sum_nonneg fun i _ => h₂ i
  have hS0 : ∑ i < n, x i = 0 := by linarith [h₁]
  refine ⟨by linarith, fun i hi => ?_⟩
  have hle : x i ≤ ∑ i < n, x i := Finset.single_le_sum (fun j _ => h₂ j) (Finset.mem_Iio.mpr hi)
  linarith [h₂ i]

@[path]
private lemma bounded_nonneg
  {n : ℕ}
  {x : ℕ → ℝ}
  {a : ℝ}
-- given
  (h₀ : ∑ i < (n + 1), x i = a)
  (h₁ : x n ≥ a)
  (h₂ : ∀ i < n + 1, x i ≥ 0) :
-- imply
  x n = a ∧ ∀ i < n, x i = 0 := by
-- proof
  rw [Nat.Iio_eq_range] at h₀
  rw [Finset.sum_range_succ] at h₀
  rw [← Nat.Iio_eq_range] at h₀
  have hnn : ∀ j < n, 0 ≤ x j := fun j hj => h₂ j (by omega)
  have hS : 0 ≤ ∑ i < n, x i := Finset.sum_nonneg (fun j hj => hnn j (by simpa using hj))
  have hS0 : ∑ i < n, x i = 0 := by linarith [h₁]
  refine ⟨by linarith, fun i hi => ?_⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => hnn j (by simpa using hj))).mp hS0 i (by simpa using hi)


-- created on 2019-04-28
-- updated on 2026-12-28
