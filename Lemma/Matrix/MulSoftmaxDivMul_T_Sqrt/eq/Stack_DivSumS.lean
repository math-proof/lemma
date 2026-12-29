import Def.Matrix.Matrix
import Instance.Analysis.SpecialFunctions.Exponential
import Lean
import Theorem.LinearAlgebra.Matrix.OfFun
import Syntax.Term.Stack
import Def.Matrix.Unexpander
import Syntax.Term.Pow_Prod
import Theorem.Matrix.EqGet.Type
open Matrix
open scoped Matrix


/--
The softmax of the query–key product, multiplied by the values, expands into
row-wise exponentials. The usual factor \(1/\sqrt d\) is absorbed into \(Q\).
-/
@[path]
private lemma main
-- given
  (Q K V : ℝ ^ (n × d)) :
-- imply
  (Q * Kᵀ).softmax * V =
    [i < n][j < d]
      ((∑ k : Fin n, V[k][j] * (Q[i] ⬝ᵥ K[k]).exp) / ∑ k : Fin n, (Q[i] ⬝ᵥ K[k]).exp) := by
-- proof
  ext i j
  let S : ℝ ^ (n × n) := Q * Kᵀ
  have hsm (k : Fin n) :
    (S.softmax) i k = (S i k).exp / ∑ k' : Fin n, (S i k').exp := by
    unfold Matrix.softmax
    simp only [Matrix.of_apply]
    unfold Function.softmax HDiv.hDiv instHDivFintypeFun Exp.exp instExpPi
    dsimp
    rw [Function.sum, finsum_eq_sum_of_fintype]
    unfold HDiv.hDiv Exp.exp
    rfl
  have hentry (k : Fin n) : S i k = Q[i] ⬝ᵥ K[k] := by
    simp [S, Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
  rw [show Q * Kᵀ = S from rfl, Matrix.mul_apply]
  simp_rw [hsm, hentry]
  let D : ℝ := ∑ k : Fin n, (Q[i] ⬝ᵥ K[k]).exp
  have hdiv :
    (∑ k : Fin n, (Q[i] ⬝ᵥ K[k]).exp / D * V[k][j]) =
      (∑ k : Fin n, V[k][j] * (Q[i] ⬝ᵥ K[k]).exp) / D := by
    have hterm (k : Fin n) :
      (Q[i] ⬝ᵥ K[k]).exp / D * V[k][j] =
        V[k][j] * (Q[i] ⬝ᵥ K[k]).exp / D := by
      rw [div_mul_eq_mul_div, mul_comm]
    simp_rw [hterm]
    exact (Finset.sum_div Finset.univ
      (fun k => V[k][j] * (Q[i] ⬝ᵥ K[k]).exp) D).symm
  simpa [D] using hdiv


-- created on 2023-05-22
-- updated on 2026-12-24
