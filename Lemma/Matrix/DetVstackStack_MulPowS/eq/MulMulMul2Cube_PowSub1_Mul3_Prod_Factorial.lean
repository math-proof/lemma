import Notation.Algebra.Power
import Lemma.Matrix.DetVstackStackS.eq.MulMul_Prod_Factorial.Ge
open Matrix Nat


@[path]
private lemma main
  {n : ℕ}
  {r : ℝ} :
-- imply
  have : Fact (3 + n = n + 3) := ⟨Nat.add_comm 3 n⟩
  (Matrix.vstack (m := 3) (m' := n)
    ([i < 3] [j < n + 3] (j : ℝ) ^ (i : ℕ) * r ^ (j : ℕ))
    ([i < n] [j < n + 3] (j : ℝ) ^ (i : ℕ)) : ℝ ^ (n + 3 × n + 3)).det =
    2 * r³ * (1 - r) ^ (3 * n) * ∏ i < n, (i ! : ℝ) := by
-- proof
  intro _
  refine (DetVstackStackS.eq.MulMul_Prod_Factorial.Ge (m := n + 3) (d := 3) (r := r) (by omega)).trans ?_
  rw [Nat.add_sub_cancel, show (3 : ℕ).choose 2 = 3 by decide,
    show ∏ i < 3, (i ! : ℝ) = 2 by norm_num [Nat.Iio_eq_range, Finset.prod_range_succ, Nat.factorial]]
  ring


-- created on 2026-10-07
-- updated on 2026-12-27
