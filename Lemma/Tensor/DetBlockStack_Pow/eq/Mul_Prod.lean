import Lemma.Matrix.DetVstackStack_MulPowS.eq.MulMulMul12Pow_Choose_2PowSub1_Mul4_Prod_Factorial
open Matrix Nat


@[path]
private lemma vandermonde_n4
  {n : ℕ}
  {r : ℝ}
-- given
  (_h : n > 0) :
-- imply
  have : Fact (4 + n = n + 4) := ⟨Nat.add_comm 4 n⟩
  (Matrix.vstack (m := 4) (m' := n)
    ([i < 4] [j < n + 4] (j : ℝ) ^ (i : ℕ) * r ^ (j : ℕ))
    ([i < n] [j < n + 4] (j : ℝ) ^ (i : ℕ)) : ℝ ^ (n + 4 × n + 4)).det =
    12 * r ^ Nat.choose 4 2 * (1 - r) ^ (4 * n) * ∏ i < n, (i ! : ℝ) :=
-- proof
  DetVstackStack_MulPowS.eq.MulMulMul12Pow_Choose_2PowSub1_Mul4_Prod_Factorial


-- created on 2026-09-27
-- updated on 2026-12-27
