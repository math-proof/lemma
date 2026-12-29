import Lemma.Matrix.DetVstackStackS_MulPowS.eq.MulMulMulMulPowS_Choose_2_Prod_Factorial.Ge
open Matrix Nat


@[path]
private lemma main
  {n : ℕ}
  {x₁ x₂ : ℝ} :
-- imply
  have : Fact (2 + n = n + 2) := ⟨Nat.add_comm 2 n⟩
  (Matrix.vstack (m := 2) (m' := n)
    ([i < 2] [j < n + 2] (j : ℝ) ^ (i : ℕ) * x₁ ^ (j : ℕ))
    ([i < n] [j < n + 2] (j : ℝ) ^ (i : ℕ) * x₂ ^ (j : ℕ)) : ℝ ^ (n + 2 × n + 2)).det =
    x₁ * x₂ ^ n.choose 2 * (x₂ - x₁) ^ (2 * n) * ∏ i < n, (i ! : ℝ) := by
-- proof
  intro _
  refine (DetVstackStackS_MulPowS.eq.MulMulMulMulPowS_Choose_2_Prod_Factorial.Ge
    (x₁ := x₁) (x₂ := x₂) (m := n + 2) (d := 2) (by omega)).trans ?_
  rw [Nat.add_sub_cancel, show (2 : ℕ).choose 2 = 1 by decide,
    show ∏ i < 2, (i ! : ℝ) = 1 by norm_num [Nat.Iio_eq_range, Finset.prod_range_succ]]
  ring


-- created on 2021-11-22
-- updated on 2026-12-27
