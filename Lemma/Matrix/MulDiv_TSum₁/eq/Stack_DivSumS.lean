import Instance.HDiv.Function.Type.Function
import Mathlib.Order.Interval.Finset.Fin
import Def.Function.Type
import Lean
import Theorem.LinearAlgebra.Matrix.OfFun
import Syntax.Term.Stack
import Def.Matrix.Unexpander
import Syntax.Term.Pow_Prod
import Theorem.Matrix.EqGet.Type
import Def.Matrix.Function
import Instance.Coe.FunctionFin.FunctionFin1FunctionFin
import Instance.Transpose.FunctionFin_Function.FunctionFin_Function
import Instance.HDiv.MatrixFin.FunctionFin_FunctionFin1.MatrixFin
import Notation.Transpose
import Def.Matrix_Fin.Matrix_Fin.Int
open Matrix Finset
open scoped Matrix Transpose


/--
Row normalization of masked similarity scores uses only the visible prefix.
Choosing exponential dot products recovers causal softmax with the scale
absorbed into the query. Feature dot products give linear attention.
-/
@[path]
private lemma main
  [Semifield α]
  {n r p : ℕ}
-- given
  (σ : (Fin r → α) → (Fin r → α) → α)
  (Q K : α ^ (n × r))
  (V : α ^ (n × p)) :
-- imply
  let A : α ^ (n × n) := ([i < n] [j < n] σ Q[i] K[j]).tril
  A / (A.sum₁ : Fin 1 → Fin n → α)ᵀ * V = [i < n]
    (∑ j ∈ Iic i, σ Q[i] K[j] • V[j]) / (∑ j ∈ Iic i, σ Q[i] K[j]) := by
-- proof
  intro A
  funext i
  have entry (j : Fin n) : A i j = if j ≤ i then σ Q[i] K[j] else 0 := by
    simp only [A, Matrix.tril, Matrix.masked_fill, Matrix.of_apply, decide_eq_true_eq,
      show (j : ℤ) - (i : ℤ) > 0 ↔ ¬ j ≤ i by omega, ite_not]
  have h : Finset.univ.filter (fun j => j ≤ i) = Finset.Iic i := by ext; simp
  rw [mul_apply_eq_vecMul, vecMul_eq_sum]
  change (∑ j : Fin n, (A i j / (A i).sum) • V[j]) = _
  simp only [entry, Function.sum, finsum_eq_sum_of_fintype, div_eq_inv_mul, mul_smul, ite_smul,
    zero_smul, ← Finset.sum_filter, h, ← Finset.smul_sum]
  exact funext fun _ => (div_eq_inv_mul _ _).symm


-- created on 2026-12-25
