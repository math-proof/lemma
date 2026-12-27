import Mathlib.Algebra.Group.ForwardDiff
import Initialize.Tactic.Attr.Basic
import Notation.Algebra.Power


@[path]
private lemma main
  {n : ℕ}
  {x xb s : ℕ → ℝ}
-- given
  (h₀ : ∀ n, xb n = (∑ k < n, x k) / n)
  (h₁ : ∀ n, s n ^ 2 = (∑ k < n, (x k - xb n)²) / ((n : ℝ) - 1))
  (h : n > 0) :
-- imply
  fwdDiff 1 (fun n => s n ^ 2) n = (x n - xb n) ^ 2 / (n + 1) - s n ^ 2 / n := by
-- proof
  have e : ∀ m c, ∑ k < m, (x k - c)² =
      ∑ k < m, x k ^ 2 - 2 * c * ∑ k < m, x k + m * c² := by
    intro m c
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [Nat.Iio_eq_range] at ih ⊢
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
      push_cast
      ring
  show s (n + 1) ^ 2 - s n ^ 2 = _
  rw [h₁ (n + 1), h₁ n, e, e, h₀ (n + 1), h₀ n]
  simp only [Nat.Iio_eq_range, Finset.sum_range_succ]
  push_cast
  obtain rfl | hn : n = 1 ∨ n ≥ 2 := by omega
  ·
    norm_num
    ring
  ·
    generalize ∑ k < n, x k = S
    generalize ∑ k < n, x k ^ 2 = Q
    have h2 : (n : ℝ) ≥ 2 := by exact_mod_cast hn
    generalize (n : ℝ) = N at h2 ⊢
    have hN : N ≠ 0 := by positivity
    have hN1 : N - 1 ≠ 0 := by linarith
    have hN2 : N + 1 ≠ 0 := by linarith
    rw [add_sub_cancel_right]
    field_simp
    ring


-- created on 2026-12-27
