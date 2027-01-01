import Initialize.Tactic.Attr.Basic
import Syntax.Term.Pow_Prod
import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
open Matrix
open scoped Matrix


/--
[feasibility_corollary_primal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/CombinatorialOptimization/code/LP/FeasibilityCorollary.lean)
-/
@[path]
private lemma main
  {m n : ℕ}
  {A : ℝ ^ (m × n)}
  {b y : Fin m → ℝ}
  {c : Fin n → ℝ}
-- given
  (h_y : ∀ j, c[j] ≤ (Aᵀ *ᵥ y) j) :
-- imply
  ∀ x : Fin n → ℝ, (A *ᵥ x = b) → (∀ j, x j ≥ 0) → c ⬝ᵥ x ≤ b ⬝ᵥ y := by
-- proof
  intro x h_Ax h_x
  calc
    _ ≤ (Aᵀ *ᵥ y) ⬝ᵥ x := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right (h_y i) (h_x i)
    _ = y ⬝ᵥ (A *ᵥ x) := by
      rw [dotProduct_comm (Aᵀ *ᵥ y) x, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        dotProduct_comm]
    _ = y ⬝ᵥ b := by rw [h_Ax]
    _ = b ⬝ᵥ y := dotProduct_comm y b


-- created on 2026-10-23
-- updated on 2027-01-01
