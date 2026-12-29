import Lemma.Matrix.MulDiv_TSum₁.eq.Stack_DivVecMulGetS.All_EqGet_Add_1AddGetS.All_EqGet_Add_1Add_VecMulVecGetS.EqGet_0.EqGet_0
import Lemma.Matrix.Sum_VecMulVecGetS.eq.MulT
import Def.Matrix_Fin.MatrixFin_Fin.Matrix_Fin
import Instance.LinearAlgebra.Matrix.FunSlice
import Theorem.GetElem.EqGet.Nat.FunctionNat
open Matrix
open scoped Matrix Transpose


/--
Appending one token to causal linear attention preserves the earlier outputs.
The new row reads the previous key–value matrix and key sum after adding
the current outer product and key. The state starts at zero for the empty
prefix and has size independent of the sequence length.
-/
@[path]
private lemma main
  [Semifield α]
  {n r p : ℕ}
  {A : (n : ℕ) → α ^ (n × n)}
  {Y : (n : ℕ) → α ^ (n × p)}
  {Q K Z : ℕ → Fin r → α}
  {V : ℕ → Fin p → α}
  {S : ℕ → α ^ (r × p)}
-- given
  (h₀ : ∀ n, A n = ((Q[:n] : α ^ (n × r)) * (K[:n] : α ^ (n × r))ᵀ).tril)
  (h₁ : ∀ n, Y n = A n / ((A n).sum₁ : Fin 1 → Fin n → α)ᵀ * (V[:n] : α ^ (n × p)))
  (h₂ : ∀ n, S n = (K[:n] : α ^ (n × r))ᵀ * (V[:n] : α ^ (n × p)))
  (h₃ : ∀ n, Z n = (K[:n] : α ^ (n × r)).sum) :
-- imply
  S (n + 1) = S n + K[n] ᵥ*ᵥ V[n] ∧
  Z (n + 1) = Z n + K[n] ∧
  Y (n + 1) = Matrix.vstack (Y n)
    (Q[n] ᵥ* S (n + 1) / Q[n] ⬝ᵥ Z (n + 1) : Fin 1 → Fin p → α) := by
-- proof
  have hs (m : ℕ) : S m = ∑ j : Fin m, K[(j : ℕ)] ᵥ*ᵥ V[(j : ℕ)] := by
    erw [h₂, ← Sum_VecMulVecGetS.eq.MulT]
    rfl
  have hz (m : ℕ) : Z m = ∑ j : Fin m, K[(j : ℕ)] := by
    rw [h₃]
    simp only [Function.sum, finsum_eq_sum_of_fintype]
    rfl
  have stepS (m : ℕ) : S (m + 1) = S m + K[m] ᵥ*ᵥ V[m] := by
    rw [hs, hs, Fin.sum_univ_castSucc]
    rfl
  have stepZ (m : ℕ) : Z (m + 1) = Z m + K[m] := by
    rw [hz, hz, Fin.sum_univ_castSucc]
    rfl
  refine ⟨stepS n, stepZ n, ?_⟩
  have row {m : ℕ} (i : Fin m) :
    Y m i = Q[(i : ℕ)] ᵥ* S (i.val + 1) / Q[(i : ℕ)] ⬝ᵥ Z (i.val + 1) := by
    rw [h₁, h₀]
    exact congrArg (fun X : α ^ (m × p) => X i) (MulDiv_TSum₁.eq.Stack_DivVecMulGetS.All_EqGet_Add_1AddGetS.All_EqGet_Add_1Add_VecMulVecGetS.EqGet_0.EqGet_0
      (K := (K[:m] : α ^ (m × r))) (V := (V[:m] : α ^ (m × p)))
      (S := fun j => S j.val) (Z := fun j => Z j.val)
      (Q[:m] : α ^ (m × r)) (by simpa using hs 0) (by simpa using hz 0)
      (fun j => stepS j.val) (fun j => stepZ j.val))
  ext i b
  rw [row i]
  simp only [Matrix.vstack, Matrix.of_apply]
  split
  · rw [row]
  · rw [show i.val = n by omega]


-- created on 2026-12-26
