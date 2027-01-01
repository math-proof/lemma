import Instance.Coe.Tensor.Tensor
import Lemma.Matrix.Get_Slice.eq.Fun_OfFun_Get
import Lemma.Matrix.Dot.eq.Fun_MulGetS
import Notation.Infixr.Dot
import Instance.Transpose.Function_Matrix_Fin.Function_Matrix_Fin
import Instance.Transpose.Matrix.Matrix
import Notation.Transpose
import Syntax.Term.Get_Slice
import Def.Matrix.Matrix
import Mathlib.Algebra.BigOperators.Pi
import Instance.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Defs
import Theorem.Matrix.Eq_Div.Type.Type.Type
import Theorem.Matrix.Eq_Mul.Type.Type.Type
import Lean
import Theorem.LinearAlgebra.Matrix.OfFun
import Syntax.Term.Stack
import Def.Matrix.Unexpander
import Syntax.Term.Pow_Prod
import Theorem.Matrix.EqGet.Type
import Instance.LinearAlgebra.Matrix.SignPow
import Lemma.Matrix.Eq_Pow_SignSub.Eq_1.All_Eq_Inv
import Lemma.Matrix.EqMul.All_EqDotS_MulVec.Eq_1
import Lemma.Matrix.Dot_MulVecGetS.eq.Dot_MulVecMulMulPowS_Sign_PowGet0ZeroLtOfLtIsLt_0ZeroLtOfLt_NatAbsSubGetS.All_EqDotS_MulVec.All_Eq_Inv.Eq_1
open Matrix
open scoped Matrix Transpose
set_option maxHeartbeats 999999


-- Keep the vector dot product distinct from batched tensor multiplication.
local infixl:72 (priority := 2100) " ⬝ᵥ " => dotProduct


private lemma rotate_rows
  [CommSemiring α]
  {n m : ℕ}
-- given
  (R : Fin n → α ^ (m × m)) (Q : α ^ (n × m)) :
-- imply
  (((Q[:, _] : α ^ (n × 1 × m)) ⬝ (Rᵀ : α ^ (n × m × m)) : Fin n → α ^ (1 × m))[:, 0] : α ^ (n × m)) = [i < n] (R[i] *ᵥ Q[i]) := by
-- proof
  erw [Get_Slice.eq.Fun_OfFun_Get]
  rw [Dot.eq.Fun_MulGetS]
  ext i j
  change (∑ k : Fin m, Q i k * R i j k) = ∑ k, R i j k * Q i k
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/--
Rotary attention collapses to relative angles for any rotation family that preserves the rotated dot product,
sends zero to the identity, and sends negation to the inverse.
-/
@[path]
private lemma main
  [ExpField α]
  {n d : ℕ}
  {τ : Fin d → α}
  {ℛ : (Fin d → α) → α ^ (d + d × d + d)}
-- given
  (h₀ : ℛ 0 = 1)
  (h₁ : ∀ φ, ℛ (-φ) = (ℛ φ)⁻¹)
  (h₂ : ∀ (φ ψ : Fin d → α) (q k : Fin (d + d) → α),
    ℛ φ *ᵥ q ⬝ᵥ ℛ ψ *ᵥ k =
      q ⬝ᵥ ℛ (ψ - φ) *ᵥ k)
  (Q K V : α ^ (n × d + d)) :
-- imply
  let R (i : Fin n) := ℛ ((i : α) • τ)
  ((((Q[:, _] : α ^ (n × 1 × d + d)) ⬝ (Rᵀ : α ^ (n × d + d × d + d)) : Fin n → α ^ (1 × d + d))[:, 0] : α ^ (n × _)) * (((K[:, _] : α ^ (n × 1 × d + d)) ⬝ (Rᵀ : α ^ (n × d + d × d + d)) : Fin n → α ^ (1 × d + d))[:, 0] : α ^ (n × _))ᵀ).softmax * V =
    [i < n]
      (∑ k : Fin n,
        Exp.exp (Q[i] ⬝ᵥ R[(k - i : ℤ).natAbs] ^ (k - i : ℤ).sign *ᵥ K[k]) • V[k]) /
      ∑ k : Fin n, Exp.exp (R[i] *ᵥ Q[i] ⬝ᵥ R[k] *ᵥ K[k]) := by
-- proof
  intro R
  rw [rotate_rows R Q, rotate_rows R K]
  let Rₑ (i k : Fin n) := R[(k - i : ℤ).natAbs] ^ (k - i : ℤ).sign
  trans
    [i < n][j < d + d]
      (∑ k : Fin n, V[k][j] * Exp.exp (Q[i] ⬝ᵥ Rₑ[i][k] *ᵥ K[k])) /
      ∑ k : Fin n, Exp.exp (R[i] *ᵥ Q[i] ⬝ᵥ R[k] *ᵥ K[k])
  ·
    ext i j
    simp only [Matrix.ofFun_apply]
    let RQ : α ^ (n × d + d) := [p < n] (R[p] *ᵥ Q[p])
    let RK : α ^ (n × d + d) := [p < n] (R[p] *ᵥ K[p])
    let S : α ^ (n × n) := RQ * RKᵀ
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
      rfl
    have hentry (k : Fin n) :
      S i k = R[i] *ᵥ Q[i] ⬝ᵥ R[k] *ᵥ K[k] := by
      simp [S, hprod, hRQ, hRK]
    have hRₑ (k : Fin n) :
      Rₑ[i][k] = ℛ ((k : α) • τ - (i : α) • τ) := by
      exact (Eq_Pow_SignSub.Eq_1.All_Eq_Inv (τ := τ) h₁ h₀ i k).symm
    have hscore (k : Fin n) :
      S i k = Q[i] ⬝ᵥ Rₑ[i][k] *ᵥ K[k] := by
      rw [hentry k]
      change ℛ ((i : α) • τ) *ᵥ Q[i] ⬝ᵥ ℛ ((k : α) • τ) *ᵥ K[k] =
        Q[i] ⬝ᵥ Rₑ[i][k] *ᵥ K[k]
      rw [h₂, ← hRₑ k]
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
    α ^ («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}») × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}»))}
  {r c : Fin n → Fin n}
-- given
  (h₀ : ℛ 0 = 1)
  (h₁ : ∀ φ, ℛ (-φ) = (ℛ φ)⁻¹)
  (h₂ : ∀ φ ψ q k,
    ℛ φ *ᵥ q ⬝ᵥ ℛ ψ *ᵥ k = q ⬝ᵥ ℛ (ψ - φ) *ᵥ k)
  (Q K V : α ^ (n × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}»))) :
-- imply
  let R (a b : Fin n) :=
    ℛ ((a : α) • «τ^{\color{magenta} r}» ++ (b : α) • «τ^{\color{magenta} c}»)
  let B (i : Fin n) := R[r[i]][«c»[i]]
  ((((Q[:, _] : α ^ (n × 1 × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}»))) ⬝ (Bᵀ : α ^ (n × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}») × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}»))) : Fin n → α ^ (1 × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}»)))[:, 0] : α ^ (n × _)) * (((K[:, _] : α ^ (n × 1 × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}»))) ⬝ (Bᵀ : α ^ (n × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}») × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}»))) : Fin n → α ^ (1 × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}»)))[:, 0] : α ^ (n × _))ᵀ).softmax * V =
    [i < n]
      (∑ j : Fin n,
        Exp.exp (Q[i] ⬝ᵥ (R[((r[j] : ℤ) - r[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt) ^ ((r[j] : ℤ) - r[i]).sign * (R[0]'(Nat.zero_lt_of_lt j.isLt))[((«c»[j] : ℤ) - «c»[i]).natAbs] ^ ((«c»[j] : ℤ) - «c»[i]).sign) *ᵥ K[j]) • V[j]) /
      ∑ j : Fin n, Exp.exp (B[i] *ᵥ Q[i] ⬝ᵥ B[j] *ᵥ K[j]) := by
-- proof
  intro R B
  rw [rotate_rows B Q, rotate_rows B K]
  unfold B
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
        V[j][t] * Exp.exp (Q[i] ⬝ᵥ (R[((r[j] : ℤ) - r[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt) ^ ((r[j] : ℤ) - r[i]).sign * (
          R[0]'(Nat.zero_lt_of_lt j.isLt))[((«c»[j] : ℤ) - «c»[i]).natAbs] ^ ((«c»[j] : ℤ) - «c»[i]).sign) *ᵥ K[j])) /
      ∑ j : Fin n, Exp.exp (R[r[i]][«c»[i]] *ᵥ Q[i] ⬝ᵥ R[r[j]][«c»[j]] *ᵥ K[j])
  ·
    ext i t
    simp only [Matrix.ofFun_apply]
    let RQ : α ^ (n × d + d) := [p < n] (R[r[p]][«c»[p]] *ᵥ Q[p])
    let RK : α ^ (n × d + d) := [p < n] (R[r[p]][«c»[p]] *ᵥ K[p])
    let S : α ^ (n × n) := RQ * RKᵀ
    have hRQ (p : Fin n) : RQ p = R[r[p]][«c»[p]] *ᵥ Q[p] := by
      ext j
      simp [RQ]
    have hRK (p : Fin n) : RK p = R[r[p]][«c»[p]] *ᵥ K[p] := by
      ext j
      simp [RK]
    have hS : (([p < n] (R[r[p]][«c»[p]] *ᵥ Q[p])) * ([p < n] (R[r[p]][«c»[p]] *ᵥ K[p]))ᵀ) = S := by
      simp [S, RQ, RK]
    erw [hS]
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
      rfl
    have hentry (j : Fin n) : S i j = R[r[i]][«c»[i]] *ᵥ Q[i] ⬝ᵥ R[r[j]][«c»[j]] *ᵥ K[j] := by
      simp [S, hprod, hRQ, hRK]
    have hscore (j : Fin n) : S i j = Q[i] ⬝ᵥ (R[((r[j] : ℤ) - r[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt) ^ ((r[j] : ℤ) - r[i]).sign * (
      R[0]'(Nat.zero_lt_of_lt j.isLt))[((«c»[j] : ℤ) - «c»[i]).natAbs] ^ ((«c»[j] : ℤ) - «c»[i]).sign) *ᵥ K[j] := by
      rw [hentry j]
      let θ (t : Fin n) : Fin d → α :=
        (r[t] : α) • «τ^{\color{magenta} r}» ++ («c»[t] : α) • «τ^{\color{magenta} c}»
      have hpow (δ : ℤ) (u : Fin «d^{\color{magenta} r}» → α) (v : Fin «d^{\color{magenta} c}» → α) :
        ℛ ((δ.natAbs : α) • u ++ (δ.natAbs : α) • v) ^ δ.sign =
          ℛ ((δ : α) • u ++ (δ : α) • v) := by
        if hδ : δ = 0 then
          subst hδ
          change Matrix.signPow _ 0 = _
          rw [Matrix.signPow]
          have hz : (0 : Fin «d^{\color{magenta} r}» → α) ++ (0 : Fin «d^{\color{magenta} c}» → α) = 0 := by
            funext t
            refine Fin.addCases (fun a => ?_) (fun a => ?_) t <;> simp [happ_left, happ_right]
          simp [hz, h₀]
        else if hδ : δ < 0 then
          have hs : δ.sign = -1 := Int.sign_eq_neg_one_of_neg hδ
          have h₁Abs : (δ : α) = - (δ.natAbs : α) := by
            rw [← Int.sign_mul_natAbs δ, hs]
            simp
          rw [hs]
          change Matrix.signPow _ (-1) = _
          rw [Matrix.signPow, ite_eq_right (by omega : ¬ 0 ≤ (-1 : ℤ))]
          simp only [Int.neg_neg, Int.toNat_one, pow_one]
          have hφ := h₁ ((δ.natAbs : α) • u ++ (δ.natAbs : α) • v)
          rw [hφ.symm]
          congr 1
          funext t
          refine Fin.addCases (fun a => ?_) (fun a => ?_) t
          · rw [Pi.neg_apply, happ_left, happ_left, h₁Abs, neg_smul, ← Pi.neg_apply]
          · rw [Pi.neg_apply, happ_right, happ_right, h₁Abs, neg_smul, ← Pi.neg_apply]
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
        (R[0]'(Nat.zero_lt_of_lt j.isLt))[((«c»[j] : ℤ) - «c»[i]).natAbs] ^ ((«c»[j] : ℤ) - «c»[i]).sign) =
        ℛ (θ j - θ i) := by
        have hgap :
          θ j - θ i =
            ((r[j] : ℤ) - r[i] : α) • «τ^{\color{magenta} r}» ++ (0 : Fin «d^{\color{magenta} c}» → α) +
            ((0 : Fin «d^{\color{magenta} r}» → α) ++ ((«c»[j] : ℤ) - «c»[i] : α) • «τ^{\color{magenta} c}») := by
          funext t
          refine Fin.addCases (fun a => ?_) (fun a => ?_) t
          · simp [happ_left, θ, Pi.sub_apply, Pi.add_apply, sub_smul]
          · simp [happ_right, θ, Pi.sub_apply, Pi.add_apply, sub_smul]
        rw [hgap, ← EqMul.All_EqDotS_MulVec.Eq_1 h₀ h₂]
        simp only [R, GetElem.getElem, Nat.cast_zero, zero_smul]
        have h₀' {p : ℕ} (m : ℕ) (w : Fin p → α) :
          (0 : Fin p → α) = (m : α) • (0 : Fin p → α) := by
          simp
        rw [h₀' (((r[j] : ℤ) - r[i]).natAbs) (0 : Fin «d^{\color{magenta} c}» → α),
          h₀' (((«c»[j] : ℤ) - «c»[i]).natAbs) (0 : Fin «d^{\color{magenta} r}» → α)]
        simp only [GetElem.getElem]
        have hrow := hpow ((r[j] : ℤ) - r[i]) «τ^{\color{magenta} r}» (0 : Fin «d^{\color{magenta} c}» → α)
        have hcol := hpow ((«c»[j] : ℤ) - «c»[i]) (0 : Fin «d^{\color{magenta} r}» → α) «τ^{\color{magenta} c}»
        simp only [GetElem.getElem] at hrow hcol
        rw [hrow, hcol]
        simp [smul_zero]
      have hR (t : Fin n) : R[r[t]][«c»[t]] = ℛ (θ t) := by
        simp [R, θ]
      rw [hR i, hR j]
      rw [hRe]
      simpa [GetElem.fin] using h₂ (θ i) (θ j) Q[i] K[j]
    rw [Matrix.mul_apply]
    simp_rw [hsm, ← hscore]
    have hden :
      (∑ j : Fin n, Exp.exp (R[r[i]][«c»[i]] *ᵥ Q[i] ⬝ᵥ R[r[j]][«c»[j]] *ᵥ K[j])) =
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
        V[j][t] * Exp.exp (Q[i] ⬝ᵥ (R[((r[j] : ℤ) - r[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt) ^ ((r[j] : ℤ) - r[i]).sign * (
          R[0]'(Nat.zero_lt_of_lt j.isLt))[((«c»[j] : ℤ) - «c»[i]).natAbs] ^ ((«c»[j] : ℤ) - «c»[i]).sign) *ᵥ K[j])) /
      ∑ j : Fin n, Exp.exp (R[r[i]][«c»[i]] *ᵥ Q[i] ⬝ᵥ R[r[j]][«c»[j]] *ᵥ K[j]) =
      (∑ j : Fin n,
        Exp.exp (Q[i] ⬝ᵥ (R[((r[j] : ℤ) - r[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt) ^ ((r[j] : ℤ) - r[i]).sign * (
          R[0]'(Nat.zero_lt_of_lt j.isLt))[((«c»[j] : ℤ) - «c»[i]).natAbs] ^ ((«c»[j] : ℤ) - «c»[i]).sign) *ᵥ K[j]) • V[j]) t /
      ∑ j : Fin n, Exp.exp (R[r[i]][«c»[i]] *ᵥ Q[i] ⬝ᵥ R[r[j]][«c»[j]] *ᵥ K[j])
    simp [Pi.smul_apply, Finset.sum_div, mul_comm]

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
    α ^ («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}») × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}»))}
  {r c z : Fin n → Fin n}
-- given
  (h₀ : ℛ 0 = 1)
  (h₁ : ∀ φ, ℛ (-φ) = (ℛ φ)⁻¹)
  (h₂ : ∀ φ ψ q k,
    ℛ φ *ᵥ q ⬝ᵥ ℛ ψ *ᵥ k = q ⬝ᵥ ℛ (ψ - φ) *ᵥ k)
  (Q K V : α ^ (n × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}»))) :
-- imply
  let R (a b c : Fin n) :=
    ℛ ((a : α) • «τ^{\color{magenta} r}» ++ (b : α) • «τ^{\color{magenta} c}» ++ (c : α) • «τ^{\color{magenta} z}»)
  let B (i : Fin n) := R[r[i]][«c»[i]][z[i]]
  ((((Q[:, _] : α ^ (n × 1 × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}»))) ⬝ (Bᵀ : α ^ (n × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}») × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}»))) : Fin n → α ^ (1 × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}»)))[:, 0] : α ^ (n × _)) * (((K[:, _] : α ^ (n × 1 × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}»))) ⬝ (Bᵀ : α ^ (n × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}») × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}»))) : Fin n → α ^ (1 × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}»)))[:, 0] : α ^ (n × _))ᵀ).softmax * V =
    [i < n]
      (∑ j : Fin n,
        Exp.exp (Q[i] ⬝ᵥ ((R[((r[j] : ℤ) - r[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt))[0]'(Nat.zero_lt_of_lt i.isLt) ^ ((r[j] : ℤ) - r[i]).sign * (R[0]'(Nat.zero_lt_of_lt j.isLt))[((«c»[j] : ℤ) - «c»[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt) ^ ((«c»[j] : ℤ) - «c»[i]).sign * ((R[0]'(Nat.zero_lt_of_lt j.isLt))[0]'(Nat.zero_lt_of_lt i.isLt))[((z[j] : ℤ) - z[i]).natAbs] ^ ((z[j] : ℤ) - z[i]).sign) *ᵥ K[j]) • V[j]) /
      ∑ j : Fin n, Exp.exp (B[i] *ᵥ Q[i] ⬝ᵥ B[j] *ᵥ K[j]) := by
-- proof
  intro R B
  rw [rotate_rows B Q, rotate_rows B K]
  unfold B
  let d : ℕ := «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}»
  trans
    [i < n][t < d + d]
      (∑ j : Fin n,
        V[j][t] * Exp.exp (Q[i] ⬝ᵥ ((R[((r[j] : ℤ) - r[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt))[0]'(Nat.zero_lt_of_lt i.isLt) ^ ((r[j] : ℤ) - r[i]).sign * (
          R[0]'(Nat.zero_lt_of_lt j.isLt))[((«c»[j] : ℤ) - «c»[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt) ^ ((«c»[j] : ℤ) - «c»[i]).sign * (
          (R[0]'(Nat.zero_lt_of_lt j.isLt))[0]'(Nat.zero_lt_of_lt i.isLt))[((z[j] : ℤ) - z[i]).natAbs] ^ ((z[j] : ℤ) - z[i]).sign) *ᵥ K[j])) /
      ∑ j : Fin n, Exp.exp (R[r[i]][«c»[i]][z[i]] *ᵥ Q[i] ⬝ᵥ R[r[j]][«c»[j]][z[j]] *ᵥ K[j])
  ·
    ext i t
    simp only [Matrix.ofFun_apply]
    let RQ : α ^ (n × d + d) := [p < n] (R[r[p]][«c»[p]][z[p]] *ᵥ Q[p])
    let RK : α ^ (n × d + d) := [p < n] (R[r[p]][«c»[p]][z[p]] *ᵥ K[p])
    let S : α ^ (n × n) := RQ * RKᵀ
    have hRQ (p : Fin n) : RQ p = R[r[p]][«c»[p]][z[p]] *ᵥ Q[p] := by
      ext j
      simp [RQ]
    have hRK (p : Fin n) : RK p = R[r[p]][«c»[p]][z[p]] *ᵥ K[p] := by
      ext j
      simp [RK]
    have hS : (([p < n] (R[r[p]][«c»[p]][z[p]] *ᵥ Q[p])) * ([p < n] (R[r[p]][«c»[p]][z[p]] *ᵥ K[p]))ᵀ) = S := by
      simp [S, RQ, RK]
    erw [hS]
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
      rfl
    have hentry (j : Fin n) :
      S i j = R[r[i]][«c»[i]][z[i]] *ᵥ Q[i] ⬝ᵥ R[r[j]][«c»[j]][z[j]] *ᵥ K[j] := by
      simp [S, hprod, hRQ, hRK]
    have hscore (j : Fin n) : S i j = Q[i] ⬝ᵥ ((R[((r[j] : ℤ) - r[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt))[0]'(Nat.zero_lt_of_lt i.isLt) ^ ((r[j] : ℤ) - r[i]).sign * (
      R[0]'(Nat.zero_lt_of_lt j.isLt))[((«c»[j] : ℤ) - «c»[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt) ^ ((«c»[j] : ℤ) - «c»[i]).sign * (
      (R[0]'(Nat.zero_lt_of_lt j.isLt))[0]'(Nat.zero_lt_of_lt i.isLt))[((z[j] : ℤ) - z[i]).natAbs] ^ ((z[j] : ℤ) - z[i]).sign) *ᵥ K[j] := by
      exact (hentry j).trans
        (Dot_MulVecGetS.eq.Dot_MulVecMulMulPowS_Sign_PowGet0ZeroLtOfLtIsLt_0ZeroLtOfLt_NatAbsSubGetS.All_EqDotS_MulVec.All_Eq_Inv.Eq_1
          h₀ h₁ h₂ Q K i j)
    rw [Matrix.mul_apply]
    simp_rw [hsm, ← hscore]
    have hden :
      (∑ j : Fin n, Exp.exp (R[r[i]][«c»[i]][z[i]] *ᵥ Q[i] ⬝ᵥ R[r[j]][«c»[j]][z[j]] *ᵥ K[j])) =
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
        V[j][t] * Exp.exp (Q[i] ⬝ᵥ ((R[((r[j] : ℤ) - r[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt))[0]'(Nat.zero_lt_of_lt i.isLt) ^ ((r[j] : ℤ) - r[i]).sign * (
          R[0]'(Nat.zero_lt_of_lt j.isLt))[((«c»[j] : ℤ) - «c»[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt) ^ ((«c»[j] : ℤ) - «c»[i]).sign * (
          (R[0]'(Nat.zero_lt_of_lt j.isLt))[0]'(Nat.zero_lt_of_lt i.isLt))[((z[j] : ℤ) - z[i]).natAbs] ^ ((z[j] : ℤ) - z[i]).sign) *ᵥ K[j])) /
      ∑ j : Fin n, Exp.exp (R[r[i]][«c»[i]][z[i]] *ᵥ Q[i] ⬝ᵥ R[r[j]][«c»[j]][z[j]] *ᵥ K[j]) =
      (∑ j : Fin n,
        Exp.exp (Q[i] ⬝ᵥ ((R[((r[j] : ℤ) - r[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt))[0]'(Nat.zero_lt_of_lt i.isLt) ^ ((r[j] : ℤ) - r[i]).sign * (
          R[0]'(Nat.zero_lt_of_lt j.isLt))[((«c»[j] : ℤ) - «c»[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt) ^ ((«c»[j] : ℤ) - «c»[i]).sign * (
          (R[0]'(Nat.zero_lt_of_lt j.isLt))[0]'(Nat.zero_lt_of_lt i.isLt))[((z[j] : ℤ) - z[i]).natAbs] ^ ((z[j] : ℤ) - z[i]).sign) *ᵥ K[j]) • V[j]) t /
      ∑ j : Fin n, Exp.exp (R[r[i]][«c»[i]][z[i]] *ᵥ Q[i] ⬝ᵥ R[r[j]][«c»[j]][z[j]] *ᵥ K[j])
    simp [Pi.smul_apply, Finset.sum_div, mul_comm]


-- created on 2026-11-21
-- updated on 2027-01-01
