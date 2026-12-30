import Lemma.Matrix.Eq_Vstack_VecMulSoftmaxVecMul_T_VstackGetS.All_Eq_Stack_VecMulSoftmaxVecMul_T_Get_Slice_Add_1.LeGet
open Matrix
open scoped Matrix


/-- Full-context causal softmax attention appends one row using all cached keys and values.
The query absorbs the scale. Restricting the inputs to each visible prefix avoids an infinite mask. -/
@[path]
private lemma main
  [ExpField α]
  {n r p : ℕ}
  {Q K : ℕ → Fin r → α}
  {V : ℕ → Fin p → α}
  {Z : (n : ℕ) → α ^ (n × p)}
-- given
  (h : ∀ n, Z n = [i < n]
    (Q[(i : ℕ)] ᵥ* (K[:(i : ℕ) + 1] : α ^ (_ × r))ᵀ).softmax ᵥ* (V[:(i : ℕ) + 1] : α ^ (_ × p))) :
-- imply
  Z (n + 1) = (Z n).vstack
    (((Q[n] ᵥ* ((K[:n] : α ^ (n × r)).vstack (K[n] : Fin 1 → Fin r → α))ᵀ).softmax ᵥ* (V[:n] : α ^ (n × p)).vstack (V[n] : Fin 1 → Fin p → α) : Fin p → α) : Fin 1 → Fin p → α) :=
-- proof
  Eq_Vstack_VecMulSoftmaxVecMul_T_VstackGetS.All_Eq_Stack_VecMulSoftmaxVecMul_T_Get_Slice_Add_1.LeGet (Q := Q) (K := K) (V := V) (a := fun _ => 0) (Nat.zero_le n) h


-- created on 2026-12-30
