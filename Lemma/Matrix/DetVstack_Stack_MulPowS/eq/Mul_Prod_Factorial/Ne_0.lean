import Lemma.Matrix.DetVstack_Stack_MulPowS.eq.Mul_Prod_Factorial
open Matrix Nat


@[path]
private lemma main
  {n : ℕ}
  {x₁ x₂ : ℝ}
-- given
  (h : x₁ ≠ 0) :
-- imply
  have : Fact (1 + n = n + 1) := ⟨Nat.add_comm 1 n⟩
  (Matrix.vstack (m := 1) (m' := n)
    (([j < n + 1] x₂ ^ (j : ℕ) : Fin (n + 1) → ℝ) : Fin 1 → Fin (n + 1) → ℝ)
    ([i < n] [j < n + 1] (j : ℝ) ^ (i : ℕ) * x₁ ^ (j : ℕ)) : ℝ ^ (n + 1 × n + 1)).det =
    x₁ ^ n.choose 2 * (x₁ - x₂) ^ n * ∏ i < n, (i ! : ℝ) := by
-- proof
  let _ := h
  exact DetVstack_Stack_MulPowS.eq.Mul_Prod_Factorial


-- created on 2020-10-14
-- updated on 2026-12-27
