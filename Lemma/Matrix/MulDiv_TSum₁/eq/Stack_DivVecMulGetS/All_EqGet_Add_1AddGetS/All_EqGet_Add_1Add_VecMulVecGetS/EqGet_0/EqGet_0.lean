import Def.Matrix.Function
import Instance.HDiv.Function.Type.Function
import Instance.OuterProduct.Function.Function.Matrix
import Notation.Infixl.OuterProduct
import Instance.Coe.FunctionFin.FunctionFin1FunctionFin
import Instance.Transpose.Matrix.Matrix
import Instance.Transpose.FunctionFin_Function.FunctionFin_Function
import Instance.HDiv.MatrixFin.FunctionFin_FunctionFin1.MatrixFin
import Notation.Transpose
import Def.Matrix_Fin.Matrix_Fin.Int
import Lemma.Matrix.MulDiv_TSum₁.eq.Stack_DivSumS
import Lemma.Finset.AddSumIio.eq.SumIic
open Matrix Finset
open scoped Matrix Transpose


/--
The attention step of equation (20) in
[Linear Attention, part 1](http://myhz0606.com/article/linear_attention_p1)
with zero regularization. The queries and keys already include the feature map.
S accumulates key–value outer products and Z accumulates keys. Both start at zero.
Each query reads both states after adding the current token. This is the sliding-window
recurrence with a window covering the full prefix, so no token is evicted.
-/
@[path]
private lemma main
  {α : Type u} [Semifield α]
  {n r p : ℕ}
  {K : α ^ (n × r)}
  {V : α ^ (n × p)}
  {S : Fin (n + 1) → α ^ (r × p)}
  {Z : Fin (n + 1) → Fin r → α}
-- given
  (Q : α ^ (n × r))
  (h₀ : S[0] = 0)
  (h₁ : Z[0] = 0)
  (h₂ : ∀ i : Fin n, S[(i : ℕ) + 1] = S[(i : ℕ)] + K[i] ᵥ*ᵥ V[i])
  (h₃ : ∀ i : Fin n, Z[(i : ℕ) + 1] = Z[(i : ℕ)] + K[i]) :
-- imply
  let A := (Q * Kᵀ).tril
  A / (A.sum₁ : Fin 1 → Fin n → α)ᵀ * V =
    [i < n] Q[i] ᵥ* S[(i : ℕ) + 1] / Q[i] ⬝ᵥ Z[(i : ℕ) + 1] := by
-- proof
  intro A
  have after (j : Fin n) : univ.filter (fun t : Fin n => t.val < j.succ.val) = Finset.Iic j := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_Iic, Fin.le_def, Fin.val_succ, Nat.lt_succ_iff]
  have hprefix {M : Type u} [AddCommMonoid M] (P : Fin (n + 1) → M) (D : Fin n → M)
    (hz : P 0 = 0) (hs : ∀ j : Fin n, P j.succ = P j.castSucc + D j) (i : Fin n) :
    P[i.succ] = ∑ j ∈ Iic i, D j := by
    have aux (k : Fin (n + 1)) :
      P k = ∑ j ∈ univ.filter (fun j : Fin n => j.val < k.val), D j := by
      induction k using Fin.induction with
      | zero => simpa using hz
      | succ j ih =>
        have before : univ.filter (fun t : Fin n => t.val < j.castSucc.val) = Finset.Iio j := by
          ext t
          simp only [mem_filter, mem_univ, true_and, mem_Iio, Fin.lt_def, Fin.val_castSucc]
        rw [before] at ih
        erw [after, ← AddSumIio.eq.SumIic D j, ← ih]
        exact hs j
    exact (aux i.succ).trans (by rw [after])
  refine (MulDiv_TSum₁.eq.Stack_DivSumS (fun q k => q ⬝ᵥ k) Q K V).trans ?_
  apply congrArg Matrix.of
  funext i
  change _ = Q[i] ᵥ* S[i.succ] / Q[i] ⬝ᵥ Z[i.succ]
  rw [hprefix S (fun j => vecMulVec K[j] V[j]) h₀ h₂ i, hprefix Z (fun j => K[j]) h₁ h₃ i]
  simp only [vecMul_sum, vecMul_vecMulVec, dotProduct_sum]


-- created on 2026-12-25
