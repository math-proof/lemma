import Def.Matrix.Matrix
import Mathlib.Algebra.BigOperators.Pi
import Instance.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Defs
import Theorem.Matrix.Eq_Div.Type.Type.Type
import Theorem.Matrix.Eq_Mul.Type.Type.Type
import Theorem.Matrix.Eq_Sub.Type.Type.Type
import Syntax.LinearAlgebra.Matrix.Notation
import Syntax.LinearAlgebra.Matrix.Pow
import Theorem.Matrix.EqGet.Type
import Instance.LinearAlgebra.Matrix.SignPow
import Lemma.Matrix.Eq_Pow_SignSub.Eq_1.All_Eq_Inv
import Lemma.Matrix.EqMul.All_EqDotS_MulVec.Eq_1
import Lemma.Matrix.Dot_MulVecGetS.eq.Dot_MulVecMulMulPowS_Sign_PowGet0ZeroLtOfLtIsLt_0ZeroLtOfLt_NatAbsSubGetS.All_EqDotS_MulVec.All_Eq_Inv.Eq_1
open Matrix
open scoped Matrix
set_option maxHeartbeats 800000


/--
Rotary attention collapses to relative angles for any rotation family that preserves the rotated dot product,
sends zero to the identity, and sends negation to the inverse.
-/
@[path]
private lemma main
  [ExpField α]
  {n d : ℕ}
  {τ : Fin d → α}
  {ℛ : (Fin d → α) → α ^ [d + d, d + d]}
-- given
  (hzero : ℛ 0 = 1)
  (h : ∀ φ, ℛ (-φ) = (ℛ φ)⁻¹)
  (hdot : ∀ (φ ψ : Fin d → α) (q k : Fin (d + d) → α),
    ℛ φ *ᵥ q ⬝ᵥ ℛ ψ *ᵥ k =
      q ⬝ᵥ ℛ (ψ - φ) *ᵥ k)
  (Q K V : α ^ [n, d + d]) :
-- imply
  let R (i : Fin n) := ℛ ((i : α) • τ)
  (([i < n] (R[i] *ᵥ Q[i])) * ([i < n] (R[i] *ᵥ K[i]))ᵀ).softmax * V =
    [i < n]
      (∑ k : Fin n,
        Exp.exp (Q[i] ⬝ᵥ R[(k - i : ℤ).natAbs] ^ (k - i : ℤ).sign *ᵥ K[k]) • V[k]) /
      ∑ k : Fin n, Exp.exp (R[i] *ᵥ Q[i] ⬝ᵥ R[k] *ᵥ K[k]) := by
-- proof
  intro R
  let Rₑ (i k : Fin n) := R[(k - i : ℤ).natAbs] ^ (k - i : ℤ).sign
  trans
    [i < n][j < d + d]
      (∑ k : Fin n, V[k][j] * Exp.exp (Q[i] ⬝ᵥ Rₑ[i][k] *ᵥ K[k])) /
      ∑ k : Fin n, Exp.exp (R[i] *ᵥ Q[i] ⬝ᵥ R[k] *ᵥ K[k])
  ·
    ext i j
    simp only [Matrix.ofFun_apply]
    let RQ : α ^ [n, d + d] := [p < n] (R[p] *ᵥ Q[p])
    let RK : α ^ [n, d + d] := [p < n] (R[p] *ᵥ K[p])
    let S : α ^ [n, n] := RQ * RKᵀ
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
      (S.softmax) i k = Exp.exp (S i k) / ∑ k' : Fin n, Exp.exp (S i k') := by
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
      S i k = R[i] *ᵥ Q[i] ⬝ᵥ R[k] *ᵥ K[k] := by
      simp [S, hprod, hRQ, hRK]
    have hRₑ (k : Fin n) :
      Rₑ[i][k] = ℛ ((k : α) • τ - (i : α) • τ) := by
      exact (Eq_Pow_SignSub.Eq_1.All_Eq_Inv (τ := τ) h hzero i k).symm
    have hscore (k : Fin n) :
      S i k = Q[i] ⬝ᵥ Rₑ[i][k] *ᵥ K[k] := by
      rw [hentry k]
      change ℛ ((i : α) • τ) *ᵥ Q[i] ⬝ᵥ ℛ ((k : α) • τ) *ᵥ K[k] =
        Q[i] ⬝ᵥ Rₑ[i][k] *ᵥ K[k]
      rw [hdot, ← hRₑ k]
    rw [Matrix.mul_apply]
    simp_rw [hsm, ← hscore]
    have hden :
      (∑ k : Fin n,
          Exp.exp (R[i] *ᵥ Q[i] ⬝ᵥ R[k] *ᵥ K[k])) =
        ∑ k : Fin n, Exp.exp (S i k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hentry k]
    rw [hden]
    let D : α := ∑ k : Fin n, Exp.exp (S i k)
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

set_option maxHeartbeats 800000


/--
Both 2D schedules share this reduction: any rotation family that sends zero to the identity,
sends negation to the inverse, and collapses to the relative angle under the dot product is
additive in the angle, and so gives the same relative-angle softmax.

Token `i` sits at row `r[i]` and column `c[i]`, and `R a b` is that rotation at the concatenated
row and column angles. Each index gap enters as the signed power of `R` at the absolute offset, so
the score depends only on the gaps.
-/
@[path]
private lemma rotary2d
  [ExpField α]
  {n «d^{\color{magenta} r}» «d^{\color{magenta} c}» : ℕ}
  {«τ^{\color{magenta} r}» : Fin «d^{\color{magenta} r}» → α}
  {«τ^{\color{magenta} c}» : Fin «d^{\color{magenta} c}» → α}
  {ℛ : (Fin («d^{\color{magenta} r}» + «d^{\color{magenta} c}») → α) →
    α ^ [«d^{\color{magenta} r}» + «d^{\color{magenta} c}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}»), «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}»)]}
  {r c : Fin n → Fin n}
-- given
  (hzero : ℛ 0 = 1)
  (hneg : ∀ φ, ℛ (-φ) = (ℛ φ)⁻¹)
  (hdot : ∀ φ ψ q k,
    ℛ φ *ᵥ q ⬝ᵥ ℛ ψ *ᵥ k = q ⬝ᵥ ℛ (ψ - φ) *ᵥ k)
  (Q K V : α ^ [n, «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}»)]) :
-- imply
  let R (a b : Fin n) :=
    ℛ ((a : α) • «τ^{\color{magenta} r}» ++ (b : α) • «τ^{\color{magenta} c}»)
  (([i < n] (R[r[i]][c[i]] *ᵥ Q[i])) * ([i < n] (R[r[i]][c[i]] *ᵥ K[i]))ᵀ).softmax * V =
    [i < n]
      (∑ j : Fin n,
        Exp.exp (Q[i] ⬝ᵥ
          (R[((r[j] : ℤ) - r[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt) ^ ((r[j] : ℤ) - r[i]).sign *
          (R[0]'(Nat.zero_lt_of_lt j.isLt))[((c[j] : ℤ) - c[i]).natAbs] ^ ((c[j] : ℤ) - c[i]).sign) *ᵥ K[j]) • V[j]) /
      ∑ j : Fin n, Exp.exp (R[r[i]][c[i]] *ᵥ Q[i] ⬝ᵥ R[r[j]][c[j]] *ᵥ K[j]) := by
-- proof
  intro R
  have happ_left {p q : ℕ} (a : Fin p → α) (b : Fin q → α) (i : Fin p) :
    (a ++ b) (Fin.castAdd q i) = a i :=
    Fin.addCases_left (motive := fun _ => α) i
  have happ_right {p q : ℕ} (a : Fin p → α) (b : Fin q → α) (i : Fin q) :
    (a ++ b) (Fin.natAdd p i) = b i :=
    Fin.addCases_right (motive := fun _ => α) i
  let d : ℕ := «d^{\color{magenta} r}» + «d^{\color{magenta} c}»
  trans
    [i < n][t < d + d]
      (∑ j : Fin n,
        V[j][t] * Exp.exp (Q[i] ⬝ᵥ
          (R[((r[j] : ℤ) - r[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt) ^ ((r[j] : ℤ) - r[i]).sign *
          (R[0]'(Nat.zero_lt_of_lt j.isLt))[((c[j] : ℤ) - c[i]).natAbs] ^ ((c[j] : ℤ) - c[i]).sign) *ᵥ K[j])) /
      ∑ j : Fin n, Exp.exp (R[r[i]][c[i]] *ᵥ Q[i] ⬝ᵥ R[r[j]][c[j]] *ᵥ K[j])
  ·
    ext i t
    simp only [Matrix.ofFun_apply]
    let RQ : α ^ [n, d + d] := [p < n] (R[r[p]][c[p]] *ᵥ Q[p])
    let RK : α ^ [n, d + d] := [p < n] (R[r[p]][c[p]] *ᵥ K[p])
    let S : α ^ [n, n] := RQ * RKᵀ
    have hRQ (p : Fin n) : RQ p = R[r[p]][c[p]] *ᵥ Q[p] := by
      ext j
      simp [RQ]
    have hRK (p : Fin n) : RK p = R[r[p]][c[p]] *ᵥ K[p] := by
      ext j
      simp [RK]
    have hS : (([p < n] (R[r[p]][c[p]] *ᵥ Q[p])) * ([p < n] (R[r[p]][c[p]] *ᵥ K[p]))ᵀ) = S := by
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
    have hentry (j : Fin n) : S i j = R[r[i]][c[i]] *ᵥ Q[i] ⬝ᵥ R[r[j]][c[j]] *ᵥ K[j] := by
      simp [S, hprod, hRQ, hRK]
    have hscore (j : Fin n) : S i j = Q[i] ⬝ᵥ
      (R[((r[j] : ℤ) - r[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt) ^ ((r[j] : ℤ) - r[i]).sign *
      (R[0]'(Nat.zero_lt_of_lt j.isLt))[((c[j] : ℤ) - c[i]).natAbs] ^ ((c[j] : ℤ) - c[i]).sign) *ᵥ K[j] := by
      rw [hentry j]
      let θ (t : Fin n) : Fin d → α :=
        (r[t] : α) • «τ^{\color{magenta} r}» ++ (c[t] : α) • «τ^{\color{magenta} c}»
      have hpow (δ : ℤ) (u : Fin «d^{\color{magenta} r}» → α) (v : Fin «d^{\color{magenta} c}» → α) :
        ℛ ((δ.natAbs : α) • u ++ (δ.natAbs : α) • v) ^ δ.sign =
          ℛ ((δ : α) • u ++ (δ : α) • v) := by
        if hδ : δ = 0 then
          subst hδ
          change Matrix.signPow _ 0 = _
          rw [Matrix.signPow]
          have hz : (0 : Fin «d^{\color{magenta} r}» → α) ++
            (0 : Fin «d^{\color{magenta} c}» → α) = 0 := by
            funext t
            refine Fin.addCases (fun a => ?_) (fun a => ?_) t <;> simp [happ_left, happ_right]
          simp [hz, hzero]
        else if hδ : δ < 0 then
          have hs : δ.sign = -1 := Int.sign_eq_neg_one_of_neg hδ
          have hnegAbs : (δ : α) = - (δ.natAbs : α) := by
            rw [← Int.sign_mul_natAbs δ, hs]
            simp
          rw [hs]
          change Matrix.signPow _ (-1) = _
          rw [Matrix.signPow, ite_eq_right (by omega : ¬ 0 ≤ (-1 : ℤ))]
          simp only [Int.neg_neg, Int.toNat_one, pow_one]
          have hφ := hneg ((δ.natAbs : α) • u ++ (δ.natAbs : α) • v)
          rw [hφ.symm]
          congr 1
          funext t
          refine Fin.addCases (fun a => ?_) (fun a => ?_) t
          · rw [Pi.neg_apply, happ_left, happ_left, hnegAbs, neg_smul, ← Pi.neg_apply]
          · rw [Pi.neg_apply, happ_right, happ_right, hnegAbs, neg_smul, ← Pi.neg_apply]
        else
          have hpos : 0 < δ := by omega
          have hs : δ.sign = 1 := Int.sign_eq_one_of_pos hpos
          have hposAbs : (δ : α) = (δ.natAbs : α) := by
            rw [← Int.sign_mul_natAbs δ, hs]
            simp
          rw [hs, hposAbs]
          change Matrix.signPow _ 1 = _
          rw [Matrix.signPow]
          simp
      have hRe :
        (R[((r[j] : ℤ) - r[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt) ^ ((r[j] : ℤ) - r[i]).sign *
        (R[0]'(Nat.zero_lt_of_lt j.isLt))[((c[j] : ℤ) - c[i]).natAbs] ^ ((c[j] : ℤ) - c[i]).sign) =
        ℛ (θ j - θ i) := by
        have hgap :
          θ j - θ i =
            ((r[j] : ℤ) - r[i] : α) • «τ^{\color{magenta} r}» ++ (0 : Fin «d^{\color{magenta} c}» → α) +
            ((0 : Fin «d^{\color{magenta} r}» → α) ++ ((c[j] : ℤ) - c[i] : α) • «τ^{\color{magenta} c}») := by
          funext t
          refine Fin.addCases (fun a => ?_) (fun a => ?_) t
          · simp [happ_left, θ, Pi.sub_apply, Pi.add_apply, sub_smul]
          · simp [happ_right, θ, Pi.sub_apply, Pi.add_apply, sub_smul]
        rw [hgap, ← EqMul.All_EqDotS_MulVec.Eq_1 hzero hdot]
        simp only [R, GetElem.getElem, Nat.cast_zero, zero_smul]
        have hzero' {p : ℕ} (m : ℕ) (w : Fin p → α) :
          (0 : Fin p → α) = (m : α) • (0 : Fin p → α) := by
          simp
        rw [hzero' (((r[j] : ℤ) - r[i]).natAbs) (0 : Fin «d^{\color{magenta} c}» → α),
          hzero' (((c[j] : ℤ) - c[i]).natAbs) (0 : Fin «d^{\color{magenta} r}» → α)]
        simp only [GetElem.getElem]
        have hrow := hpow ((r[j] : ℤ) - r[i]) «τ^{\color{magenta} r}» (0 : Fin «d^{\color{magenta} c}» → α)
        have hcol := hpow ((c[j] : ℤ) - c[i]) (0 : Fin «d^{\color{magenta} r}» → α) «τ^{\color{magenta} c}»
        simp only [GetElem.getElem] at hrow hcol
        rw [hrow, hcol]
        simp [smul_zero]
      have hR (t : Fin n) : R[r[t]][c[t]] = ℛ (θ t) := by
        simp [R, θ]
      rw [hR i, hR j]
      rw [hRe]
      simpa [GetElem.fin] using hdot (θ i) (θ j) Q[i] K[j]
    rw [Matrix.mul_apply]
    simp_rw [hsm, ← hscore]
    have hden :
      (∑ j : Fin n, Exp.exp (R[r[i]][c[i]] *ᵥ Q[i] ⬝ᵥ R[r[j]][c[j]] *ᵥ K[j])) =
        ∑ j : Fin n, Exp.exp (S i j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hentry j]
    rw [hden]
    let D : α := ∑ j : Fin n, Exp.exp (S i j)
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
      (∑ j : Fin n,
        V[j][t] * Exp.exp (Q[i] ⬝ᵥ
          (R[((r[j] : ℤ) - r[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt) ^ ((r[j] : ℤ) - r[i]).sign *
          (R[0]'(Nat.zero_lt_of_lt j.isLt))[((c[j] : ℤ) - c[i]).natAbs] ^ ((c[j] : ℤ) - c[i]).sign) *ᵥ K[j])) /
      ∑ j : Fin n, Exp.exp (R[r[i]][c[i]] *ᵥ Q[i] ⬝ᵥ R[r[j]][c[j]] *ᵥ K[j]) =
      (∑ j : Fin n,
        Exp.exp (Q[i] ⬝ᵥ
          (R[((r[j] : ℤ) - r[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt) ^ ((r[j] : ℤ) - r[i]).sign *
          (R[0]'(Nat.zero_lt_of_lt j.isLt))[((c[j] : ℤ) - c[i]).natAbs] ^ ((c[j] : ℤ) - c[i]).sign) *ᵥ K[j]) • V[j]) t /
      ∑ j : Fin n, Exp.exp (R[r[i]][c[i]] *ᵥ Q[i] ⬝ᵥ R[r[j]][c[j]] *ᵥ K[j])
    simp [Pi.smul_apply, Finset.sum_div, mul_comm]

set_option maxHeartbeats 800000


/--
Both 3D schedules share this reduction: any rotation family that sends zero to the identity,
sends negation to the inverse, and collapses to the relative angle under the dot product is
additive in the angle, and so gives the same relative-angle softmax on a 3D grid.
-/
@[path]
private lemma rotary3d
  [ExpField α]
  {n «d^{\color{magenta} r}» «d^{\color{magenta} c}» «d^{\color{magenta} z}» : ℕ}
  {«τ^{\color{magenta} r}» : Fin «d^{\color{magenta} r}» → α}
  {«τ^{\color{magenta} c}» : Fin «d^{\color{magenta} c}» → α}
  {«τ^{\color{magenta} z}» : Fin «d^{\color{magenta} z}» → α}
  {ℛ : (Fin («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}») → α) →
    α ^ [«d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}»), «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}»)]}
  {r c z : Fin n → Fin n}
-- given
  (hzero : ℛ 0 = 1)
  (hneg : ∀ φ, ℛ (-φ) = (ℛ φ)⁻¹)
  (hdot : ∀ φ ψ q k,
    ℛ φ *ᵥ q ⬝ᵥ ℛ ψ *ᵥ k = q ⬝ᵥ ℛ (ψ - φ) *ᵥ k)
  (Q K V : α ^ [n, «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}»)]) :
-- imply
  let R (a b c : Fin n) :=
    ℛ ((a : α) • «τ^{\color{magenta} r}» ++ (b : α) • «τ^{\color{magenta} c}» ++ (c : α) • «τ^{\color{magenta} z}»)
  (([i < n] (R[r[i]][c[i]][z[i]] *ᵥ Q[i])) * ([i < n] (R[r[i]][c[i]][z[i]] *ᵥ K[i]))ᵀ).softmax * V =
    [i < n]
      (∑ j : Fin n,
        Exp.exp (Q[i] ⬝ᵥ
          ((R[((r[j] : ℤ) - r[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt))[0]'(Nat.zero_lt_of_lt i.isLt) ^ ((r[j] : ℤ) - r[i]).sign *
          (R[0]'(Nat.zero_lt_of_lt j.isLt))[((c[j] : ℤ) - c[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt) ^ ((c[j] : ℤ) - c[i]).sign *
          ((R[0]'(Nat.zero_lt_of_lt j.isLt))[0]'(Nat.zero_lt_of_lt i.isLt))[((z[j] : ℤ) - z[i]).natAbs] ^ ((z[j] : ℤ) - z[i]).sign) *ᵥ K[j]) • V[j]) /
      ∑ j : Fin n, Exp.exp (R[r[i]][c[i]][z[i]] *ᵥ Q[i] ⬝ᵥ R[r[j]][c[j]][z[j]] *ᵥ K[j]) := by
-- proof
  intro R
  let d : ℕ := «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}»
  trans
    [i < n][t < d + d]
      (∑ j : Fin n,
        V[j][t] * Exp.exp (Q[i] ⬝ᵥ
          ((R[((r[j] : ℤ) - r[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt))[0]'(Nat.zero_lt_of_lt i.isLt) ^ ((r[j] : ℤ) - r[i]).sign *
          (R[0]'(Nat.zero_lt_of_lt j.isLt))[((c[j] : ℤ) - c[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt) ^ ((c[j] : ℤ) - c[i]).sign *
          ((R[0]'(Nat.zero_lt_of_lt j.isLt))[0]'(Nat.zero_lt_of_lt i.isLt))[((z[j] : ℤ) - z[i]).natAbs] ^ ((z[j] : ℤ) - z[i]).sign) *ᵥ K[j])) /
      ∑ j : Fin n, Exp.exp (R[r[i]][c[i]][z[i]] *ᵥ Q[i] ⬝ᵥ R[r[j]][c[j]][z[j]] *ᵥ K[j])
  ·
    ext i t
    simp only [Matrix.ofFun_apply]
    let RQ : α ^ [n, d + d] := [p < n] (R[r[p]][c[p]][z[p]] *ᵥ Q[p])
    let RK : α ^ [n, d + d] := [p < n] (R[r[p]][c[p]][z[p]] *ᵥ K[p])
    let S : α ^ [n, n] := RQ * RKᵀ
    have hRQ (p : Fin n) : RQ p = R[r[p]][c[p]][z[p]] *ᵥ Q[p] := by
      ext j
      simp [RQ]
    have hRK (p : Fin n) : RK p = R[r[p]][c[p]][z[p]] *ᵥ K[p] := by
      ext j
      simp [RK]
    have hS : (([p < n] (R[r[p]][c[p]][z[p]] *ᵥ Q[p])) * ([p < n] (R[r[p]][c[p]][z[p]] *ᵥ K[p]))ᵀ) = S := by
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
    have hentry (j : Fin n) :
      S i j = R[r[i]][c[i]][z[i]] *ᵥ Q[i] ⬝ᵥ R[r[j]][c[j]][z[j]] *ᵥ K[j] := by
      simp [S, hprod, hRQ, hRK]
    have hscore (j : Fin n) : S i j = Q[i] ⬝ᵥ
      ((R[((r[j] : ℤ) - r[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt))[0]'(Nat.zero_lt_of_lt i.isLt) ^ ((r[j] : ℤ) - r[i]).sign *
      (R[0]'(Nat.zero_lt_of_lt j.isLt))[((c[j] : ℤ) - c[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt) ^ ((c[j] : ℤ) - c[i]).sign *
      ((R[0]'(Nat.zero_lt_of_lt j.isLt))[0]'(Nat.zero_lt_of_lt i.isLt))[((z[j] : ℤ) - z[i]).natAbs] ^ ((z[j] : ℤ) - z[i]).sign) *ᵥ K[j] := by
      exact (hentry j).trans
        (Dot_MulVecGetS.eq.Dot_MulVecMulMulPowS_Sign_PowGet0ZeroLtOfLtIsLt_0ZeroLtOfLt_NatAbsSubGetS.All_EqDotS_MulVec.All_Eq_Inv.Eq_1
          hzero hneg hdot Q K i j)
    rw [Matrix.mul_apply]
    simp_rw [hsm, ← hscore]
    have hden :
      (∑ j : Fin n, Exp.exp (R[r[i]][c[i]][z[i]] *ᵥ Q[i] ⬝ᵥ R[r[j]][c[j]][z[j]] *ᵥ K[j])) =
        ∑ j : Fin n, Exp.exp (S i j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hentry j]
    rw [hden]
    let D : α := ∑ j : Fin n, Exp.exp (S i j)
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
      (∑ j : Fin n,
        V[j][t] * Exp.exp (Q[i] ⬝ᵥ
          ((R[((r[j] : ℤ) - r[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt))[0]'(Nat.zero_lt_of_lt i.isLt) ^ ((r[j] : ℤ) - r[i]).sign *
          (R[0]'(Nat.zero_lt_of_lt j.isLt))[((c[j] : ℤ) - c[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt) ^ ((c[j] : ℤ) - c[i]).sign *
          ((R[0]'(Nat.zero_lt_of_lt j.isLt))[0]'(Nat.zero_lt_of_lt i.isLt))[((z[j] : ℤ) - z[i]).natAbs] ^ ((z[j] : ℤ) - z[i]).sign) *ᵥ K[j])) /
      ∑ j : Fin n, Exp.exp (R[r[i]][c[i]][z[i]] *ᵥ Q[i] ⬝ᵥ R[r[j]][c[j]][z[j]] *ᵥ K[j]) =
      (∑ j : Fin n,
        Exp.exp (Q[i] ⬝ᵥ
          ((R[((r[j] : ℤ) - r[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt))[0]'(Nat.zero_lt_of_lt i.isLt) ^ ((r[j] : ℤ) - r[i]).sign *
          (R[0]'(Nat.zero_lt_of_lt j.isLt))[((c[j] : ℤ) - c[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt) ^ ((c[j] : ℤ) - c[i]).sign *
          ((R[0]'(Nat.zero_lt_of_lt j.isLt))[0]'(Nat.zero_lt_of_lt i.isLt))[((z[j] : ℤ) - z[i]).natAbs] ^ ((z[j] : ℤ) - z[i]).sign) *ᵥ K[j]) • V[j]) t /
      ∑ j : Fin n, Exp.exp (R[r[i]][c[i]][z[i]] *ᵥ Q[i] ⬝ᵥ R[r[j]][c[j]][z[j]] *ᵥ K[j])
    simp [Pi.smul_apply, Finset.sum_div, mul_comm]


-- created on 2026-11-21
-- updated on 2026-12-13
