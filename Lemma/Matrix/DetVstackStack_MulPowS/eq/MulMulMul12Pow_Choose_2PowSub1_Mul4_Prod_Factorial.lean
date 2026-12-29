import Lemma.Matrix.DetVstackStackS.eq.MulMul_Prod_Factorial.Ge
open Matrix Nat


@[path]
private lemma main
  {n : ℕ}
  {r : ℝ} :
-- imply
  have : Fact (4 + n = n + 4) := ⟨Nat.add_comm 4 n⟩
  (Matrix.vstack (m := 4) (m' := n)
    ([i < 4] [j < n + 4] (j : ℝ) ^ (i : ℕ) * r ^ (j : ℕ))
    ([i < n] [j < n + 4] (j : ℝ) ^ (i : ℕ)) : ℝ ^ (n + 4 × n + 4)).det =
    12 * r ^ Nat.choose 4 2 * (1 - r) ^ (4 * n) * ∏ i < n, (i ! : ℝ) := by
-- proof
  intro _
  refine (DetVstackStackS.eq.MulMul_Prod_Factorial.Ge (m := n + 4) (d := 4) (r := r) (by omega)).trans ?_
  rw [Nat.add_sub_cancel,
    show ∏ i < 4, (i ! : ℝ) = 12 by norm_num [Nat.Iio_eq_range, Finset.prod_range_succ, Nat.factorial]]
  ring


-- created on 2026-10-07
-- updated on 2026-12-27
