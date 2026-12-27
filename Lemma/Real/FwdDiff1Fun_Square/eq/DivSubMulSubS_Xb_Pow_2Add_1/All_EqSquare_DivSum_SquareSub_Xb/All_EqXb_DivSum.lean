import Mathlib.Algebra.Group.ForwardDiff
import Initialize.Tactic.Attr.Basic
import Notation.Algebra.Power


@[path]
private lemma main
  {n : ℕ}
  {x xb σ : ℕ → ℝ}
-- given
  (h₀ : ∀ n, xb n = (∑ k < n, x k) / n)
  (h₁ : ∀ n, σ n ^ 2 = (∑ k < n, (x k - xb n)²) / n) :
-- imply
  fwdDiff 1 (fun n => σ n ^ 2) n = ((x n - xb (n + 1)) * (x n - xb n) - σ n ^ 2) / (n + 1) := by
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
  show σ (n + 1) ^ 2 - σ n ^ 2 = _
  rw [h₁ (n + 1), h₁ n, e, e, h₀ (n + 1), h₀ n]
  simp only [Nat.Iio_eq_range, Finset.sum_range_succ]
  push_cast
  obtain rfl | hn := Nat.eq_zero_or_pos n
  ·
    simp
    ring
  ·
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
    ring


-- created on 2026-12-27
