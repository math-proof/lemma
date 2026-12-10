import Def.Matrix.Matrix
import Mathlib.Algebra.BigOperators.Pi
import Instance.Analysis.SpecialFunctions.Exponential
import Instance.LinearAlgebra.Matrix.Div
import Syntax.LinearAlgebra.Matrix.Notation
import Syntax.LinearAlgebra.Matrix.Pow
import Theorem.Matrix.EqGet.Type
import Instance.LinearAlgebra.Matrix.SignPow
import Lemma.Matrix.Eq_Pow_SignSub.Eq_1.All_Eq_Inv.Eq_Stack_SMul
open Matrix Real
open scoped Matrix


/--
Rotary attention collapses to relative angles for any rotation family that preserves the rotated dot product,
sends zero to the identity, and sends negation to the inverse.
-/
@[path]
private lemma main
  {n d : ℕ}
  {τ : Fin d → ℝ}
  {ℛ : (Fin d → ℝ) → ℝ ^ [d + d, d + d]}
-- given
  (hdot : ∀ (α β : Fin d → ℝ) (q k : Fin (d + d) → ℝ),
    ℛ α *ᵥ q ⬝ᵥ ℛ β *ᵥ k =
      q ⬝ᵥ ℛ (β - α) *ᵥ k)
  (h : ∀ φ, ℛ (-φ) = (ℛ φ)⁻¹)
  (hzero : ℛ 0 = 1)
  (Q K V : ℝ ^ [n, d + d]) :
-- imply
  let θ := [i < n] ((i : ℝ) • τ)
  let R (i : Fin n) := ℛ θ[i]
  let Rₑ (i k : Fin n) :=
    R[(k - i : ℤ).natAbs] ^ (k - i : ℤ).sign
  (([i < n] (R[i] *ᵥ Q[i])) *
      ([i < n] (R[i] *ᵥ K[i]))ᵀ / √(d + d : ℝ)).softmax * V =
    [i < n]
      (∑ k : Fin n, (Q[i] ⬝ᵥ Rₑ[i][k] *ᵥ K[k] / √(d + d : ℝ)).exp • V[k]) /
        ∑ k : Fin n,
          (R[i] *ᵥ Q[i] ⬝ᵥ R[k] *ᵥ K[k] / √(d + d : ℝ)).exp := by
-- proof
  intro θ R Rₑ
  trans
    [i < n][j < d + d]
      (∑ k : Fin n, V[k][j] * (Q[i] ⬝ᵥ Rₑ[i][k] *ᵥ K[k] / √(d + d : ℝ)).exp) /
        ∑ k : Fin n, (R[i] *ᵥ Q[i] ⬝ᵥ R[k] *ᵥ K[k] / √(d + d : ℝ)).exp
  ·
    ext i j
    simp only [Matrix.ofFun_apply]
    let RQ : ℝ ^ [n, d + d] := [p < n] (R[p] *ᵥ Q[p])
    let RK : ℝ ^ [n, d + d] := [p < n] (R[p] *ᵥ K[p])
    let S : ℝ ^ [n, n] := RQ * RKᵀ / √(d + d : ℝ)
    have hRQ (p : Fin n) : RQ p = R[p] *ᵥ Q[p] := by
      ext j
      simp [RQ]
    have hRK (p : Fin n) : RK p = R[p] *ᵥ K[p] := by
      ext j
      simp [RK]
    have hS : (([p < n] (R[p] *ᵥ Q[p])) *
        ([p < n] (R[p] *ᵥ K[p]))ᵀ / √(d + d : ℝ)) = S := by
      simp [S, RQ, RK]
    rw [hS]
    have hsm (k : Fin n) :
      (S.softmax) i k = (S i k).exp / ∑ k' : Fin n, (S i k').exp := by
      unfold Matrix.softmax
      simp only [Matrix.of_apply]
      unfold Function.softmax HDiv.hDiv instHDivFintypeFun Exp.exp instExpPi
      dsimp
      rw [Function.sum, finsum_eq_sum_of_fintype]
      unfold HDiv.hDiv Exp.exp
      rfl
    have hprod (k : Fin n) : (RQ * RKᵀ) i k = RQ i ⬝ᵥ RK k := by
      simp [Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
    have hentry (k : Fin n) :
      S i k = R[i] *ᵥ Q[i] ⬝ᵥ R[k] *ᵥ K[k] / √(d + d : ℝ) := by
      simp [S, Matrix.div_apply, hprod, hRQ, hRK]
    have hRₑ (k : Fin n) :
      Rₑ[i][k] = ℛ ((θ[k] - θ[i])) := by
      simpa [Rₑ, R, instGetElemFinNat] using
        (Eq_Pow_SignSub.Eq_1.All_Eq_Inv.Eq_Stack_SMul rfl h hzero i k).symm
    have hscore (k : Fin n) :
      S i k = Q[i] ⬝ᵥ Rₑ[i][k] *ᵥ K[k] / √(d + d : ℝ) := by
      rw [hentry k]
      change ℛ θ[i] *ᵥ Q[i] ⬝ᵥ ℛ θ[k] *ᵥ K[k] / √(d + d : ℝ) =
        Q[i] ⬝ᵥ Rₑ[i][k] *ᵥ K[k] / √(d + d : ℝ)
      rw [hdot θ[i] θ[k] Q[i] K[k], ← hRₑ k]
    rw [Matrix.mul_apply]
    simp_rw [hsm, ← hscore]
    have hden :
      (∑ k : Fin n,
          (R[i] *ᵥ Q[i] ⬝ᵥ R[k] *ᵥ K[k] / √(d + d : ℝ)).exp) =
        ∑ k : Fin n, (S i k).exp := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hentry k]
    rw [hden]
    let D : ℝ := ∑ k : Fin n, (S i k).exp
    have hdiv :
      (∑ k : Fin n, (S i k).exp / D * V[k][j]) =
        (∑ k : Fin n, V[k][j] * (S i k).exp) / D := by
      have hterm (k : Fin n) :
        (S i k).exp / D * V[k][j] = V[k][j] * (S i k).exp / D := by
        rw [div_mul_eq_mul_div, mul_comm]
      simp_rw [hterm]
      exact (Finset.sum_div Finset.univ (fun k => V[k][j] * (S i k).exp) D).symm
    simpa [D, Matrix.mul_apply] using hdiv
  ·
    ext i j
    change
      (∑ k : Fin n, V[k][j] * (Q[i] ⬝ᵥ Rₑ[i][k] *ᵥ K[k] / √(d + d : ℝ)).exp) /
        ∑ k : Fin n, (R[i] *ᵥ Q[i] ⬝ᵥ R[k] *ᵥ K[k] / √(d + d : ℝ)).exp =
        (∑ k : Fin n, (Q[i] ⬝ᵥ Rₑ[i][k] *ᵥ K[k] / √(d + d : ℝ)).exp • V[k]) j /
          ∑ k : Fin n, (R[i] *ᵥ Q[i] ⬝ᵥ R[k] *ᵥ K[k] / √(d + d : ℝ)).exp
    simp [Pi.smul_apply, Finset.sum_div, mul_comm]


-- created on 2026-11-21
-- updated on 2026-12-10
