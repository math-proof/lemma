import Lemma.Matrix.DetVstack_Stack_MulPowS.eq.MulMulMul_Pow_Choose_2_Prod_Factorial
open Matrix Nat


@[path]
private lemma vandermonde_n2
  {n : ℕ}
  {r : ℝ}
-- given
  (_h : n > 0) :
-- imply
  have : Fact (2 + n = n + 2) := ⟨Nat.add_comm 2 n⟩
  (Matrix.vstack (m := 2) (m' := n)
    ([i < 2] [j < n + 2] (j : ℝ) ^ (i : ℕ) * r ^ (j : ℕ))
    ([i < n] [j < n + 2] (j : ℝ) ^ (i : ℕ)) : ℝ ^ (n + 2 × n + 2)).det =
    r * (1 - r) ^ (2 * n) * ∏ j < n, (j ! : ℝ) := by
-- proof
  simpa only [one_pow, mul_one] using
    DetVstack_Stack_MulPowS.eq.MulMulMul_Pow_Choose_2_Prod_Factorial (n := n) (x₁ := r) (x₂ := 1)


-- created on 2026-09-27
-- updated on 2026-12-27
