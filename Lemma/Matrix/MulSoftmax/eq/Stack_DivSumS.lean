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


@[path]
private lemma main
-- given
  (A : ℝ ^ (m × n))
  (V : ℝ ^ (n × d)) :
-- imply
  A.softmax * V = [i < m] (∑ j : Fin n, V[j] * A[i][j].exp) / A[i].exp.sum := by
-- proof
  ext i l
  change (∑ j : Fin n, A[i][j].exp / A[i].exp.sum * V[j][l]) =
    (∑ j : Fin n, V[j] * A[i][j].exp) l / A[i].exp.sum
  rw [Finset.sum_apply, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [div_mul_eq_mul_div, mul_comm]
  rfl

/-- With the scale absorbed into `Q`, each attention row is the weighted
sum of the value rows divided by the sum of the exponential weights. -/
@[path]
private lemma scaled_dot_product_attention
-- given
  (Q K V : ℝ ^ (n × d)) :
-- imply
  (Q * Kᵀ).softmax * V =
    [i < n] (∑ j : Fin n, V[j] * (Q[i] ⬝ᵥ K[j]).exp) / (Q[i] ᵥ* Kᵀ).exp.sum :=
-- proof
  main (Q * Kᵀ) V


-- created on 2023-06-18
-- updated on 2026-12-21
