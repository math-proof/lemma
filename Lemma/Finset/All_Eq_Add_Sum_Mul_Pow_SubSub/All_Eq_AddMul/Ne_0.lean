import Initialize.Tactic.Attr.Basic
open Matrix


@[path]
private lemma main
  {x f : ℕ → ℝ}
  {c : ℝ}
-- given
  (_ : c ≠ 0)
  (h : ∀ n, x (n + 1) = c * x n + f n) :
-- imply
  ∀ n, x n = x 0 * c ^ n + ∑ k ∈ Finset.range n, f k * c ^ (n - k - 1) := by
-- proof
  have hstep : ∀ n, ∑ k ∈ Finset.range (n + 1), f k * c ^ (n + 1 - k - 1) = c * ∑ k ∈ Finset.range n, f k * c ^ (n - k - 1) + f n := by
    intro n
    rw [Finset.sum_range_succ, Finset.mul_sum, show n + 1 - n - 1 = 0 by omega, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [show n + 1 - k - 1 = n - k - 1 + 1 by omega, pow_succ]
    ring
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h, ih, hstep]
    ring


-- created on 2026-12-27
