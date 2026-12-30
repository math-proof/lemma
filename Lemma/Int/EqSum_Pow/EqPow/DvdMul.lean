import Initialize.Tactic.Attr.Basic


/--
[Module_End_sum_range_pow_eq_zero_of_pow_eq_one_of_mul_dvd](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_Module_End_sum_range_pow_eq_zero_of_pow_eq_one_of_mul_dvd.lean)
-/
@[path]
private lemma main
  [CommRing R] [AddCommGroup V] [Module R V]
  {p d n : ℕ} [CharP R p]
  {T : Module.End R V}
-- given
  (h₀ : p * d ∣ n)
  (h₁ : T ^ d = 1) :
-- imply
  ∑ i < n, T ^ i = 0 := by
-- proof
  obtain ⟨c, rfl⟩ := h₀
  have hblock : ∀ m : ℕ, ∑ i < (d * m), T ^ i = m • ∑ i < d, T ^ i := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.Iio_eq_range]
      rw [mul_zero, Finset.sum_range_zero, zero_smul]
    | succ m ih =>
      simp only [Nat.Iio_eq_range] at ih ⊢
      rw [mul_add, mul_one, Finset.sum_range_add, ih, add_smul, one_smul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_add, pow_mul, h₁, one_pow, one_mul]
  rw [show p * d * c = d * (p * c) by ring, hblock, mul_smul, ← p.cast_smul_eq_nsmul R,
    CharP.cast_eq_zero, zero_smul]


-- created on 2026-10-05
-- updated on 2026-12-30
