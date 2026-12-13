import Def.Matrix.Matrix
import Instance.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Defs
import Theorem.Matrix.Eq_Div.Type.Type.Type
import Theorem.Matrix.Eq_Mul.Type.Type.Type
import Theorem.Matrix.Eq_Sub.Type.Type.Type
import Syntax.LinearAlgebra.Matrix.Notation
import Syntax.LinearAlgebra.Matrix.Pow
import Theorem.Matrix.EqGet.Type
open Matrix Real
open scoped Matrix


/--
The softmax of the scaled query–key matrix, multiplied by the values, expands into
row-wise exponentials:

\[
\bigl((QK^{\top})/\sqrt d\bigr)_{\mathrm{softmax}}V
=\Bigl[\frac{\sum_k V_{kj}\exp(Q_i\cdot K_k/\sqrt d)}
{\sum_k\exp(Q_i\cdot K_k/\sqrt d)}\Bigr]_{ij}.
\]
-/
@[path]
private lemma main
-- given
  (Q K V : ℝ ^ [n, d]) :
-- imply
  (Q * Kᵀ / √(d : ℝ)).softmax * V =
    [i < n][j < d]
      (∑ k : Fin n, V[k][j] * (Q[i] ⬝ᵥ K[k] / √(d : ℝ)).exp) /
        ∑ k : Fin n, (Q[i] ⬝ᵥ K[k] / √(d : ℝ)).exp := by
-- proof
  ext i j
  let S : ℝ ^ [n, n] := Q * Kᵀ / √(d : ℝ)
  have hS : (Q * Kᵀ / √(d : ℝ)) = S := rfl
  have hsm (k : Fin n) :
    (S.softmax) i k = (S i k).exp / ∑ k' : Fin n, (S i k').exp := by
    unfold Matrix.softmax
    simp only [Matrix.of_apply]
    unfold Function.softmax HDiv.hDiv instHDivFintypeFun Exp.exp instExpPi
    dsimp
    rw [Function.sum, finsum_eq_sum_of_fintype]
    unfold HDiv.hDiv Exp.exp
    rfl
  have hprod (k : Fin n) : (Q * Kᵀ) i k = Q[i] ⬝ᵥ K[k] := by
    simp [Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
  have hentry (k : Fin n) : S i k = Q[i] ⬝ᵥ K[k] / √(d : ℝ) := by
    simp [S, Matrix.div_apply, hprod]
  rw [hS, Matrix.mul_apply]
  simp_rw [hsm, hentry]
  let D : ℝ := ∑ k : Fin n, (Q[i] ⬝ᵥ K[k] / √(d : ℝ)).exp
  have hdiv :
    (∑ k : Fin n, (Q[i] ⬝ᵥ K[k] / √(d : ℝ)).exp / D * V[k][j]) =
      (∑ k : Fin n, V[k][j] * (Q[i] ⬝ᵥ K[k] / √(d : ℝ)).exp) / D := by
    have hterm (k : Fin n) :
      (Q[i] ⬝ᵥ K[k] / √(d : ℝ)).exp / D * V[k][j] =
        V[k][j] * (Q[i] ⬝ᵥ K[k] / √(d : ℝ)).exp / D := by
      rw [div_mul_eq_mul_div, mul_comm]
    simp_rw [hterm]
    exact (Finset.sum_div Finset.univ
      (fun k => V[k][j] * (Q[i] ⬝ᵥ K[k] / √(d : ℝ)).exp) D).symm
  simpa [D] using hdiv


-- created on 2023-05-22
-- updated on 2026-12-07
