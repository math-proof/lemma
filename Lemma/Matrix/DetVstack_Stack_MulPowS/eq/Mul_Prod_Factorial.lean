import Lemma.Matrix.DetVstackStackS_MulPowS.eq.MulMulMulMulPowS_Choose_2_Prod_Factorial.Ge
import Def.Matrix_Fin.MatrixFin_Fin.Matrix_Fin
import Instance.Coe.FunctionFin.FunctionFin1FunctionFin
import Instance.CoeDep.Matrix_Fin.Type.Matrix_Fin
import Lemma.Matrix.CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq
open Matrix Nat


@[path]
private lemma main
  {n : ℕ}
  {x₁ x₂ : ℝ} :
-- imply
  have : Fact (1 + n = n + 1) := ⟨Nat.add_comm 1 n⟩
  (Matrix.vstack (m := 1) (m' := n)
    (([j < n + 1] x₂ ^ (j : ℕ) : Fin (n + 1) → ℝ) : Fin 1 → Fin (n + 1) → ℝ)
    ([i < n] [j < n + 1] (j : ℝ) ^ (i : ℕ) * x₁ ^ (j : ℕ)) : ℝ ^ (n + 1 × n + 1)).det =
    x₁ ^ n.choose 2 * (x₁ - x₂) ^ n * ∏ i < n, (i ! : ℝ) := by
-- proof
  intro _
  refine Eq.trans ?_ ((DetVstackStackS_MulPowS.eq.MulMulMulMulPowS_Choose_2_Prod_Factorial.Ge
    (m := n + 1) (d := 1) (x₁ := x₂) (x₂ := x₁) (by omega)).trans ?_)
  ·
    apply congrArg Matrix.det
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.add_comm 1 n),
      CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (show 1 + (n + 1 - 1) = n + 1 by omega)]
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [Matrix.vstack]
  ·
    rw [show (1 : ℕ).choose 2 = 0 by decide, Nat.add_sub_cancel,
      show ∏ i < 1, (i ! : ℝ) = 1 by norm_num [Nat.Iio_eq_range, Finset.prod_range_succ]]
    ring


-- created on 2026-10-07
-- updated on 2026-12-27
