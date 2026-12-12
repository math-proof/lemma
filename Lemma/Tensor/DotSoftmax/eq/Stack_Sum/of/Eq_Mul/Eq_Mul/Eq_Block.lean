import Def.Matrix.Matrix
import Instance.Analysis.SpecialFunctions.Exponential
import Syntax.LinearAlgebra.Matrix.Notation
import Syntax.LinearAlgebra.Matrix.Pow
import Theorem.Matrix.EqGet.Type
import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
import Instance.LinearAlgebra.Matrix.SignPow
import Lemma.Matrix.DotMulSRotary.eq.Dot_MulRotarySub
import Lemma.Matrix.EqRotary01
import Lemma.Matrix.InvRotary.eq.TRotary
import Lemma.Matrix.Mul_Rotary.eq.RotaryAdd
import Lemma.Matrix.RotaryNeg.eq.TRotary
open Fin Matrix Real
open scoped Matrix
set_option maxHeartbeats 800000


/--
2D rotary position encoding. Token `i` sits at row `r i` and column `c i`, and
`R a b` is the rotary embedding of that grid point.

The score between tokens `i` and `j` depends only on the index gaps. Each gap is
the signed power of `R` at the absolute offset, as in
[the one-dimensional schedule](?lemma=Matrix.MulSoftmaxMul_TStack_MulVecGetS.eq.Stack_DivSumS).
When both gaps are nonnegative this is
[the grid rotation at the difference](?lemma=Matrix.MulT_Get.eq.Get_Sub.Ge.Ge).
The temperature \( 1/\sqrt{d} \) is absorbed into \( Q \) (pass \( Q/\sqrt{d} \)).
-/
@[path]
private lemma main
  {n «d^{\color{magenta} r}» «d^{\color{magenta} c}» : ℕ}
  {«τ^{\color{magenta} r}» : Fin «d^{\color{magenta} r}» → ℝ}
  {«τ^{\color{magenta} c}» : Fin «d^{\color{magenta} c}» → ℝ}
  {r c : Fin n → Fin n}
  {Q K V : ℝ ^ [n, «d^{\color{magenta} r}» + «d^{\color{magenta} c}» +
      («d^{\color{magenta} r}» + «d^{\color{magenta} c}»)]} :
-- imply
  let R (a b : Fin n) :=
    (Fin.append ((a : ℝ) • «τ^{\color{magenta} r}») ((b : ℝ) • «τ^{\color{magenta} c}»)).rotary
  let Rₑ (i j : Fin n) :=
    let δr : ℤ := (r[j] : ℤ) - r i
    let δc : ℤ := ((c)[j] : ℤ) - c i
    R[δr.natAbs][0]'(Nat.zero_lt_of_lt (r i).isLt) ^ δr.sign *
      (R[0]'(Nat.zero_lt_of_lt (c i).isLt))[δc.natAbs] ^ δc.sign
  (([i < n] (R[r i][c i] *ᵥ Q[i])) * ([i < n] (R[r i][c i] *ᵥ K[i]))ᵀ).softmax * V =
    [i < n]
      (∑ j : Fin n, Exp.exp (Q[i] ⬝ᵥ Rₑ[i][j] *ᵥ K[j]) • V[j]) /
        ∑ j : Fin n, Exp.exp (R[r i][c i] *ᵥ Q[i] ⬝ᵥ R[r[j]][(c)[j]] *ᵥ K[j]) := by
-- proof
  intro R Rₑ
  let d : ℕ := «d^{\color{magenta} r}» + «d^{\color{magenta} c}»
  trans
    [i < n][t < d + d]
      (∑ j : Fin n, V[j][t] * Exp.exp (Q[i] ⬝ᵥ Rₑ[i][j] *ᵥ K[j])) /
        ∑ j : Fin n, Exp.exp (R[r i][c i] *ᵥ Q[i] ⬝ᵥ R[r[j]][(c)[j]] *ᵥ K[j])
  ·
    ext i t
    simp only [Matrix.ofFun_apply]
    let RQ : ℝ ^ [n, d + d] := [p < n] (R[r p][c p] *ᵥ Q[p])
    let RK : ℝ ^ [n, d + d] := [p < n] (R[r p][c p] *ᵥ K[p])
    let S : ℝ ^ [n, n] := RQ * RKᵀ
    have hRQ (p : Fin n) : RQ p = R[r p][c p] *ᵥ Q[p] := by
      ext j
      simp [RQ]
    have hRK (p : Fin n) : RK p = R[r p][c p] *ᵥ K[p] := by
      ext j
      simp [RK]
    have hS : (([p < n] (R[r p][c p] *ᵥ Q[p])) * ([p < n] (R[r p][c p] *ᵥ K[p]))ᵀ) = S := by
      simp [S, RQ, RK]
    rw [hS]
    have hsm (j : Fin n) :
      S.softmax i j = Exp.exp (S i j) / ∑ j' : Fin n, Exp.exp (S i j') := by
      unfold Matrix.softmax
      simp only [Matrix.of_apply]
      unfold Function.softmax HDiv.hDiv instHDivFintypeFun Exp.exp instExpPi
      dsimp
      rw [Function.sum, finsum_eq_sum_of_fintype]
      unfold HDiv.hDiv Exp.exp
      rfl
    have hprod (j : Fin n) : (RQ * RKᵀ) i j = RQ i ⬝ᵥ RK j := by
      simp [Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
    have hentry (j : Fin n) : S i j = R[r i][c i] *ᵥ Q[i] ⬝ᵥ R[r[j]][(c)[j]] *ᵥ K[j] := by
      simp [S, hprod, hRQ, hRK]
    have hscore (j : Fin n) : S i j = Q[i] ⬝ᵥ Rₑ[i][j] *ᵥ K[j] := by
      rw [hentry j]
      let θ (t : Fin n) : Fin d → ℝ :=
        Fin.append ((r t : ℝ) • «τ^{\color{magenta} r}») ((c t : ℝ) • «τ^{\color{magenta} c}»)
      have hpow {p q : ℕ} (δ : ℤ) (u : Fin p → ℝ) (v : Fin q → ℝ) :
        (Fin.append ((δ.natAbs : ℝ) • u) ((δ.natAbs : ℝ) • v)).rotary ^ δ.sign =
          (Fin.append ((δ : ℝ) • u) ((δ : ℝ) • v)).rotary := by
        if hδ : δ = 0 then
          subst hδ
          change Matrix.signPow _ 0 = _
          rw [Matrix.signPow]
          have hz : Fin.append (0 : Fin p → ℝ) (0 : Fin q → ℝ) = 0 := by
            funext t
            refine Fin.addCases (fun a => ?_) (fun a => ?_) t <;> simp [Fin.append]
          simp [hz, EqRotary01]
        else if hδ : δ < 0 then
          have hs : δ.sign = -1 := Int.sign_eq_neg_one_of_neg hδ
          have hnegAbs : (δ : ℝ) = - (δ.natAbs : ℝ) := by
            rw [← Int.sign_mul_natAbs δ, hs]
            simp
          rw [hs]
          change Matrix.signPow _ (-1) = _
          rw [Matrix.signPow, ite_eq_right (by omega : ¬ 0 ≤ (-1 : ℤ))]
          simp only [Int.neg_neg, Int.toNat_one, pow_one]
          rw [InvRotary.eq.TRotary, ← RotaryNeg.eq.TRotary]
          congr 1
          funext t
          refine Fin.addCases (fun a => ?_) (fun a => ?_) t
          · rw [Pi.neg_apply, Fin.append_left, Fin.append_left, hnegAbs, neg_smul, ← Pi.neg_apply]
          · rw [Pi.neg_apply, Fin.append_right, Fin.append_right, hnegAbs, neg_smul, ← Pi.neg_apply]
        else
          have hpos : 0 < δ := by omega
          have hs : δ.sign = 1 := Int.sign_eq_one_of_pos hpos
          have hposAbs : (δ : ℝ) = (δ.natAbs : ℝ) := by
            rw [← Int.sign_mul_natAbs δ, hs]
            simp
          rw [hs, hposAbs]
          change Matrix.signPow _ 1 = _
          rw [Matrix.signPow]
          simp
      have hRe : Rₑ i j = (θ j - θ i).rotary := by
        have hgap :
          θ j - θ i =
            Fin.append ((((r[j] : ℤ) - r i : ℝ) • «τ^{\color{magenta} r}»)) 0 +
              Fin.append 0 (((((c)[j] : ℤ) - c i : ℝ) • «τ^{\color{magenta} c}»)) := by
          funext t
          refine Fin.addCases (fun a => ?_) (fun a => ?_) t
          · simp [θ, Fin.append_left, Pi.sub_apply, Pi.add_apply, sub_smul]
          · simp [θ, Fin.append_right, Pi.sub_apply, Pi.add_apply, sub_smul]
        dsimp only [Rₑ]
        rw [hgap, ← Mul_Rotary.eq.RotaryAdd]
        simp only [R, GetElem.getElem, Nat.cast_zero, zero_smul]
        have hzero {p : ℕ} (m : ℕ) (w : Fin p → ℝ) :
          (0 : Fin p → ℝ) = (m : ℝ) • (0 : Fin p → ℝ) := by
          simp
        rw [hzero (((r[j] : ℤ) - r i).natAbs) (0 : Fin «d^{\color{magenta} c}» → ℝ),
          hzero ((((c)[j] : ℤ) - c i).natAbs) (0 : Fin «d^{\color{magenta} r}» → ℝ)]
        simp only [GetElem.getElem]
        have hrow := hpow ((r[j] : ℤ) - r i) «τ^{\color{magenta} r}» (0 : Fin «d^{\color{magenta} c}» → ℝ)
        have hcol := hpow (((c)[j] : ℤ) - c i) (0 : Fin «d^{\color{magenta} r}» → ℝ) «τ^{\color{magenta} c}»
        simp only [GetElem.getElem] at hrow hcol
        rw [hrow, hcol]
        simp [smul_zero]
      have hR (t : Fin n) : R[r t][c t] = (θ t).rotary := by
        simp [R, θ]
      simpa [hR, hRe, GetElem.fin] using
        DotMulSRotary.eq.Dot_MulRotarySub (θ i) (θ j) Q[i] K[j]
    rw [Matrix.mul_apply]
    simp_rw [hsm, ← hscore]
    have hden :
      (∑ j : Fin n, Exp.exp (R[r i][c i] *ᵥ Q[i] ⬝ᵥ R[r[j]][(c)[j]] *ᵥ K[j])) =
        ∑ j : Fin n, Exp.exp (S i j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hentry j]
    rw [hden]
    let D : ℝ := ∑ j : Fin n, Exp.exp (S i j)
    have hdiv :
      (∑ j : Fin n, Exp.exp (S i j) / D * V[j][t]) =
        (∑ j : Fin n, V[j][t] * Exp.exp (S i j)) / D := by
      have hterm (j : Fin n) :
        Exp.exp (S i j) / D * V[j][t] = V[j][t] * Exp.exp (S i j) / D := by
        rw [div_mul_eq_mul_div, mul_comm]
      simp_rw [hterm]
      exact (Finset.sum_div Finset.univ (fun j => V[j][t] * Exp.exp (S i j)) D).symm
    simpa [D, Matrix.mul_apply] using hdiv
  ·
    ext i t
    change
      (∑ j : Fin n, V[j][t] * Exp.exp (Q[i] ⬝ᵥ Rₑ[i][j] *ᵥ K[j])) /
        ∑ j : Fin n, Exp.exp (R[r i][c i] *ᵥ Q[i] ⬝ᵥ R[r[j]][(c)[j]] *ᵥ K[j]) =
      (∑ j : Fin n, Exp.exp (Q[i] ⬝ᵥ Rₑ[i][j] *ᵥ K[j]) • V[j]) t /
        ∑ j : Fin n, Exp.exp (R[r i][c i] *ᵥ Q[i] ⬝ᵥ R[r[j]][(c)[j]] *ᵥ K[j])
    simp [Pi.smul_apply, Finset.sum_div, mul_comm]


-- created on 2023-09-18
-- updated on 2026-12-12
