import Initialize.Tactic.Attr.Basic
import Def.FunctionFin_Real.Matrix_Fin_Real
import Def.Matrix.Matrix
import Instance.GetElem.Matrix.Type.Function.Fun_True
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Instance.Analysis.SpecialFunctions.Exponential
import Instance.LinearAlgebra.Matrix.Div
import Syntax.LinearAlgebra.Matrix.Notation
import Syntax.LinearAlgebra.Matrix.Pow
import Theorem.Matrix.EqGet.Type
import Lemma.Matrix.DotMulSRotary.eq.Dot_MulRotarySub
open Fin Matrix Real
open scoped Matrix


/--
2D rotary position encoding (row index \( r \), column index \( c \)).
With a linear angle schedule \( \theta_i = i\,\tau \), the softmax attention of the
rotated queries and keys collapses to relative positions: the score between token
\( i \) and \( k \) depends only on \( \theta_k - \theta_i \).
The temperature \( 1/\sqrt{d} \) is absorbed into \( Q \) (pass \( Q/\sqrt{d} \)).
-/
@[path]
private lemma plane
  {n «d^{\color{magenta} r}» «d^{\color{magenta} c}» : ℕ}
  {«τ^{\color{magenta} r}» : Fin «d^{\color{magenta} r}» → ℝ}
  {«τ^{\color{magenta} c}» : Fin «d^{\color{magenta} c}» → ℝ}
  {r c : Fin n → Fin n}
  {Q K V : ℝ ^ [n, («d^{\color{magenta} r}» + «d^{\color{magenta} c}») +
      («d^{\color{magenta} r}» + «d^{\color{magenta} c}»)]} :
-- imply
  let θ (i : Fin n) : Fin («d^{\color{magenta} r}» + «d^{\color{magenta} c}») → ℝ :=
    Fin.append ((r i : ℝ) • «τ^{\color{magenta} r}») ((c i : ℝ) • «τ^{\color{magenta} c}»)
  let R (i : Fin n) := (θ i).rotary
  let Rₑ (i k : Fin n) := (θ k - θ i).rotary
  (([i < n] (R[i] *ᵥ Q[i])) * ([i < n] (R[i] *ᵥ K[i]))ᵀ).softmax * V =
    [i < n]
      (∑ k : Fin n, Exp.exp (Q[i] ⬝ᵥ Rₑ[i][k] *ᵥ K[k]) • V[k]) /
        ∑ k : Fin n, Exp.exp (R[i] *ᵥ Q[i] ⬝ᵥ R[k] *ᵥ K[k]) := by
-- proof
  intro θ R Rₑ
  let d : ℕ := «d^{\color{magenta} r}» + «d^{\color{magenta} c}»
  trans
    [i < n][j < d + d]
      (∑ k : Fin n, V[k][j] * Exp.exp (Q[i] ⬝ᵥ Rₑ[i][k] *ᵥ K[k])) /
        ∑ k : Fin n, Exp.exp (R[i] *ᵥ Q[i] ⬝ᵥ R[k] *ᵥ K[k])
  ·
    ext i j
    simp only [Matrix.ofFun_apply]
    let RQ : ℝ ^ [n, d + d] := [p < n] (R[p] *ᵥ Q[p])
    let RK : ℝ ^ [n, d + d] := [p < n] (R[p] *ᵥ K[p])
    let S : ℝ ^ [n, n] := RQ * RKᵀ
    have hRQ (p : Fin n) : RQ p = R[p] *ᵥ Q[p] := by
      ext j
      simp [RQ]
    have hRK (p : Fin n) : RK p = R[p] *ᵥ K[p] := by
      ext j
      simp [RK]
    have hS : (([p < n] (R[p] *ᵥ Q[p])) * ([p < n] (R[p] *ᵥ K[p]))ᵀ) = S := by
      simp [S, RQ, RK]
    rw [hS]
    have hsm (k : Fin n) :
        S.softmax i k = Exp.exp (S i k) / ∑ k' : Fin n, Exp.exp (S i k') := by
      unfold Matrix.softmax
      simp only [Matrix.of_apply]
      unfold Function.softmax HDiv.hDiv instHDivFintypeFun Exp.exp instExpPi
      dsimp
      rw [Function.sum, finsum_eq_sum_of_fintype]
      unfold HDiv.hDiv Exp.exp
      rfl
    have hprod (k : Fin n) : (RQ * RKᵀ) i k = RQ i ⬝ᵥ RK k := by
      simp [Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
    have hentry (k : Fin n) : S i k = R[i] *ᵥ Q[i] ⬝ᵥ R[k] *ᵥ K[k] := by
      simp [S, hprod, hRQ, hRK]
    have hscore (k : Fin n) : S i k = Q[i] ⬝ᵥ Rₑ[i][k] *ᵥ K[k] := by
      rw [hentry k]
      simpa [R, Rₑ] using DotMulSRotary.eq.Dot_MulRotarySub (θ i) (θ k) Q[i] K[k]
    rw [Matrix.mul_apply]
    simp_rw [hsm, ← hscore]
    let D : ℝ := ∑ k : Fin n, Exp.exp (S i k)
    have hdiv :
        (∑ k : Fin n, Exp.exp (S i k) / D * V[k][j]) =
          (∑ k : Fin n, V[k][j] * Exp.exp (S i k)) / D := by
      have hterm (k : Fin n) :
          Exp.exp (S i k) / D * V[k][j] = V[k][j] * Exp.exp (S i k) / D := by
        rw [div_mul_eq_mul_div, mul_comm]
      simp_rw [hterm]
      exact (Finset.sum_div Finset.univ (fun k => V[k][j] * Exp.exp (S i k)) D).symm
    simpa [D, Matrix.mul_apply] using hdiv
  ·
    ext i j
    change
      (∑ k : Fin n, V[k][j] * Exp.exp (Q[i] ⬝ᵥ Rₑ[i][k] *ᵥ K[k])) /
        ∑ k : Fin n, Exp.exp (R[i] *ᵥ Q[i] ⬝ᵥ R[k] *ᵥ K[k]) =
      (∑ k : Fin n, Exp.exp (Q[i] ⬝ᵥ Rₑ[i][k] *ᵥ K[k]) • V[k]) j /
        ∑ k : Fin n, Exp.exp (R[i] *ᵥ Q[i] ⬝ᵥ R[k] *ᵥ K[k])
    simp [Pi.smul_apply, Finset.sum_div, mul_comm]


-- created on 2023-09-18
-- updated on 2026-12-12
