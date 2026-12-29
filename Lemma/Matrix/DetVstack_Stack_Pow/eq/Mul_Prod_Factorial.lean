import Lemma.Matrix.DetVstack_Stack_MulPowS.eq.Mul_Prod_Factorial
open Matrix Nat


@[path]
private lemma main
  {n : ℕ}
  {r : ℝ} :
-- imply
  have : Fact (1 + n = n + 1) := ⟨Nat.add_comm 1 n⟩
  (Matrix.vstack (m := 1) (m' := n)
    (([j < n + 1] r ^ (j : ℕ) : Fin (n + 1) → ℝ) : Fin 1 → Fin (n + 1) → ℝ)
    ([i < n] [j < n + 1] (j : ℝ) ^ (i : ℕ)) : ℝ ^ (n + 1 × n + 1)).det =
    (1 - r) ^ n * ∏ i < n, (i ! : ℝ) := by
-- proof
  simpa only [one_pow, mul_one, one_mul] using
    DetVstack_Stack_MulPowS.eq.Mul_Prod_Factorial (n := n) (x₁ := 1) (x₂ := r)


-- created on 2026-10-07
-- updated on 2026-12-27
