import Lean
import Theorem.LinearAlgebra.Matrix.OfFun
import Syntax.Term.Stack
import Def.Matrix.Unexpander
import Def.Matrix_Fin.Matrix_Fin.Int
import Lemma.Matrix.Sum_VecMulVecGetS.eq.MulT
import Mathlib.Algebra.BigOperators.Intervals
import Def.Matrix_Fin.MatrixFin_Fin.Matrix_Fin
import Instance.LinearAlgebra.Matrix.FunSlice
import Theorem.GetElem.EqGet.Nat.FunctionNat
import Def.Matrix.Function
import Instance.Coe.FunctionFin.FunctionFin1FunctionFin
import Instance.Transpose.Matrix.Matrix
import Instance.Transpose.FunctionFin_Function.FunctionFin_Function
import Instance.HDiv.MatrixFin.FunctionFin_FunctionFin1.MatrixFin
import Instance.HDiv.Function.Type.Function
import Instance.HMul.Matrix.Type.Matrix
import Instance.HMul.FunctionFin.Type.FunctionFin
import Notation.Transpose
open Matrix Finset
open scoped Matrix Transpose


/--
Sliding-window causal linear attention keeps at most l tokens, including
the current token. Appending a token preserves earlier outputs. The new row
reads the updated key–value matrix and key sum. Both states add the new
contribution and discard the oldest one when the window overflows.
The queries and keys already include the feature map.
-/
@[path]
private lemma main
  [NeZero (l : ℕ)]
  {α : Type u} [Field α]
  {n r p : ℕ}
  {A : (n : ℕ) → α ^ (n × n)}
  {Y : (n : ℕ) → α ^ (n × p)}
  {Q K Z : ℕ → Fin r → α}
  {V : ℕ → Fin p → α}
  {S : ℕ → α ^ (r × p)}
-- given
  (h₀ : ∀ n, A n = ((Q[:n] : α ^ (n × r)) * (K[:n] : α ^ (n × r))ᵀ).tril.triu (1 - (l : ℤ)))
  (h₁ : ∀ n, Y n = A n / ((A n).sum₁ : Fin 1 → Fin n → α)ᵀ * (V[:n] : α ^ (n × p)))
  (h₂ : ∀ n, S n = (K[(n - l : ℕ):n] : α ^ (_ × r))ᵀ * (V[(n - l : ℕ):n] : α ^ (_ × p)))
  (h₃ : ∀ n, Z n = (K[(n - l : ℕ):n] : α ^ (_ × r)).sum) :
-- imply
  S (n + 1) = S n + K[n] ᵥ*ᵥ V[n] - K[n - l] ᵥ*ᵥ V[n - l] * ((l ≤ n : Bool).toNat : α) ∧
  Z (n + 1) = Z n + K[n] - K[n - l] * ((l ≤ n : Bool).toNat : α) ∧
  Y (n + 1) = Matrix.vstack (Y n)
    (Q[n] ᵥ* S (n + 1) / Q[n] ⬝ᵥ Z (n + 1) : Fin 1 → Fin p → α) := by
-- proof
  have := NeZero.ne l
  have hs (n : ℕ) : S n = ∑ j ∈ Ico (n - l) n, vecMulVec K[j] V[j] := by
    rw [h₂ n]
    erw [← Sum_VecMulVecGetS.eq.MulT, sum_Ico_eq_sum_range, Finset.sum_range]
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.add_comm (n - l) j.val]
    rfl
  have hz (n : ℕ) : Z n = ∑ j ∈ Ico (n - l) n, K[j] := by
    rw [sum_Ico_eq_sum_range, Finset.sum_range]
    simp only [h₃ n, Function.sum, finsum_eq_sum_of_fintype, Nat.add_comm (n - l)]
    rfl
  have update {M : Type u} [AddCommGroup M] (f : ℕ → M) :
    (∑ j ∈ Ico (n + 1 - l) (n + 1), f j) =
      (∑ j ∈ Ico (n - l) n, f j) + f n - (if l ≤ n then f (n - l) else 0) := by
    rw [← sub_add_eq_add_sub]
    let a := n - l
    change _ = (∑ j ∈ Ico a n, f j) - (if l ≤ n then f a else 0) + f n
    rw [sum_Ico_succ_top (by omega)]
    if hl : l ≤ n then
      rw [ite_eq_left hl, sum_eq_sum_Ico_succ_bot (show a < n by omega) f, show n + 1 - l = a + 1 by omega]
      simp
    else
      simp [hl, a, Nat.sub_eq_zero_of_le (show n + 1 ≤ l by omega), Nat.sub_eq_zero_of_le (show n ≤ l by omega)]
  refine ⟨?_, ?_, ?_⟩
  ·
    have hm (X : α ^ (r × p)) : X * ((l ≤ n : Bool).toNat : α) = if l ≤ n then X else 0 := by
      ext i j
      change X i j * ((l ≤ n : Bool).toNat : α) = _
      by_cases hlt : l ≤ n <;> simp [hlt]
    rw [hm, hs, hs]
    exact update (fun j => vecMulVec K[j] V[j])
  ·
    have hv (x : Fin r → α) : x * ((l ≤ n : Bool).toNat : α) = if l ≤ n then x else 0 := by
      funext i
      change x i * ((l ≤ n : Bool).toNat : α) = _
      by_cases hlt : l ≤ n <;> simp [hlt]
    rw [hv, hz, hz]
    exact update K
  ·
    let R (t : ℕ) :=
      Q[t] ᵥ* (∑ j ∈ Ico (t + 1 - l) (t + 1), vecMulVec K[j] V[j]) / Q[t] ⬝ᵥ (∑ j ∈ Ico (t + 1 - l) (t + 1), K[j])
    have row {m : ℕ} (i : Fin m) : (Y m) i = R i.val := by
      have entry (j : Fin m) : A m i j =
          if i.val + 1 - l ≤ j.val ∧ j.val ≤ i.val then Q[i] ⬝ᵥ K[j] else 0 := by
        simp only [h₀ m, Matrix.triu, Matrix.tril, Matrix.masked_fill, Matrix.of_apply, decide_eq_true_eq]
        split_ifs <;> first | rfl | omega
      have windowSum {M : Type u} [AddCommMonoid M] (f : ℕ → M) :
        (∑ j : Fin m, if i.val + 1 - l ≤ j.val ∧ j.val ≤ i.val then f j.val else 0) =
          ∑ j ∈ Ico (i.val + 1 - l) (i.val + 1), f j := by
        rw [← Finset.sum_filter]
        apply sum_bij (fun j _ => j.val)
        ·
          intro j hj
          simp only [mem_filter, mem_univ, true_and] at hj
          exact mem_Ico.mpr ⟨hj.1, Nat.lt_succ_of_le hj.2⟩
        · exact fun _ _ _ _ he => Fin.ext he
        ·
          intro j hj
          rw [mem_Ico] at hj
          refine ⟨⟨j, by omega⟩, ?_, rfl⟩
          simp only [mem_filter, mem_univ, true_and]
          omega
        ·
          intros
          rfl
      rw [h₁ m]
      rw [mul_apply_eq_vecMul, vecMul_eq_sum]
      change (∑ j : Fin m, (A m i j / (A m i).sum) • V[j]) = _
      simp only [Function.sum, finsum_eq_sum_of_fintype, entry, div_eq_inv_mul, mul_smul,
        ite_smul, zero_smul, ← Finset.smul_sum]
      erw [windowSum (fun j => Q[i] ⬝ᵥ K[j]), windowSum (fun j => (Q[i] ⬝ᵥ K[j]) • V[j])]
      simp only [R, vecMul_sum, vecMul_vecMulVec, dotProduct_sum]
      funext b
      exact (div_eq_inv_mul _ _).symm
    have last : R n = Q[n] ᵥ* S (n + 1) / Q[n] ⬝ᵥ Z (n + 1) := by
      rw [hs, hz]
    ext i b
    rw [row i]
    simp only [Matrix.vstack, Matrix.of_apply]
    split
    · rw [row]
    ·
      rw [show i.val = n by omega, last]


-- created on 2026-12-26
