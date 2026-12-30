import Lemma.Matrix.Eq_Vstack_VecMulSoftmaxVecMul_T_VstackGetS.All_Eq_Stack_VecMulSoftmaxVecMul_T_Get_Slice_Add_1.LeGet
open Matrix
open scoped Matrix


/-- Sliding-window attention retains at most l earlier keys and values plus the current token. -/
@[path]
private lemma main
  [ExpField α]
  {l n r p : ℕ}
  {Q K : ℕ → Fin r → α}
  {V : ℕ → Fin p → α}
  {Z : (n : ℕ) → α ^ (n × p)}
-- given
  (h : ∀ n, Z n = [i < n]
    (Q[(i : ℕ)] ᵥ* (K[((i : ℕ) - l : ℕ):(i : ℕ) + 1] : α ^ (_ × r))ᵀ).softmax ᵥ* (V[((i : ℕ) - l : ℕ):(i : ℕ) + 1] : α ^ (_ × p))) :
-- imply
  Z (n + 1) = (Z n).vstack
    (((Q[n] ᵥ* ((K[(n - l : ℕ):n] : α ^ (_ × r)).vstack (K[n] : Fin 1 → Fin r → α))ᵀ).softmax ᵥ* (V[(n - l : ℕ):n] : α ^ (_ × p)).vstack (V[n] : Fin 1 → Fin p → α) : Fin p → α) : Fin 1 → Fin p → α) :=
-- proof
  Eq_Vstack_VecMulSoftmaxVecMul_T_VstackGetS.All_Eq_Stack_VecMulSoftmaxVecMul_T_Get_Slice_Add_1.LeGet (Q := Q) (K := K) (V := V) (a := fun i => i - l) (Nat.sub_le n l) h


-- created on 2026-12-30
