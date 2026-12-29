import Lemma.Matrix.DetVstackStackS_MulPowS.eq.MulMulMulMulPowS_Choose_2_Prod_Factorial.Ge
open Matrix Nat


@[path]
private lemma main
  {m d : ℕ}
  {r : ℝ}
-- given
  (h : m ≥ d) :
-- imply
  have : Fact (d + (m - d) = m) := ⟨Nat.add_sub_of_le h⟩
  (Matrix.vstack
    ([i < d] [j < m] (j : ℝ) ^ (i : ℕ) * r ^ (j : ℕ))
    ([i < m - d] [j < m] (j : ℝ) ^ (i : ℕ)) : ℝ ^ (m × m)).det =
    r ^ d.choose 2 * (1 - r) ^ (d * (m - d)) * (∏ i < d, (i ! : ℝ)) * ∏ i < m - d, (i ! : ℝ) := by
-- proof
  simpa only [one_pow, mul_one, one_mul] using
    DetVstackStackS_MulPowS.eq.MulMulMulMulPowS_Choose_2_Prod_Factorial.Ge
      (x₁ := r) (x₂ := 1) h


-- created on 2021-11-25
-- updated on 2026-12-27
