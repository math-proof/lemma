import Notation.Algebra.Power
import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {n_A n_B : ℕ}
  {x_A x_B : ℕ → ℝ}
  {a b c δ : ℝ}
-- given
  (h₀ : a = (∑ k < n_A, x_A k) / n_A)
  (h₁ : b = (∑ k < n_B, x_B k) / n_B)
  (h₂ : δ = b - a)
  (h₃ : c = a + δ * n_B / (n_A + n_B)) :
-- imply
  ∑ k < n_A, (x_A k - c)² + ∑ k < n_B, (x_B k - c)² = ∑ k < n_A, (x_A k - a)² + ∑ k < n_B, (x_B k - b)² + δ² * n_A * n_B / (n_A + n_B) := by
-- proof
  have expand : ∀ (m : ℕ) (z : ℕ → ℝ) (c : ℝ), ∑ k < m, (z k - c)² = ∑ k < m, z k ^ 2 - 2 * c * ∑ k < m, z k + m * c² := by
    intro m z c
    induction m with
    | zero => simp
    | succ m ih =>
      try simp only [Nat.Iio_eq_range] at *
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      push_cast
      ring
  have mean : ∀ (m : ℕ) (z : ℕ → ℝ) (c : ℝ), c = (∑ k < m, z k) / m → ∑ k < m, z k = m * c := by
    intro m z c hc
    obtain hm | hm := Nat.eq_zero_or_pos m
    ·
      subst hm
      simp
    ·
      rw [hc]
      field_simp
  have hc : c = (n_A * a + n_B * b) / (n_A + n_B) := by
    rw [h₃, h₂]
    obtain hN | hN := Nat.eq_zero_or_pos (n_A + n_B)
    ·
      have hA0 : n_A = 0 := by omega
      have hB0 : n_B = 0 := by omega
      subst hA0 hB0
      rw [h₀]
      simp
    ·
      have hN' : ((n_A : ℝ) + n_B) ≠ 0 := by
        have : (0 : ℝ) < (n_A : ℝ) + n_B := by exact_mod_cast hN
        exact this.ne'
      field_simp
      ring
  rw [h₂]
  have hSA := mean n_A x_A a h₀
  have hSB := mean n_B x_B b h₁
  rw [expand, expand, expand, expand, hSA, hSB]
  obtain hN | hN := Nat.eq_zero_or_pos (n_A + n_B)
  ·
    have hA0 : n_A = 0 := by omega
    have hB0 : n_B = 0 := by omega
    subst hA0 hB0
    simp
  ·
    have hN' : ((n_A : ℝ) + n_B) ≠ 0 := by
      have : (0 : ℝ) < (n_A : ℝ) + n_B := by exact_mod_cast hN
      exact this.ne'
    rw [hc]
    field_simp
    ring


-- created on 2023-11-08
-- updated on 2026-12-21
