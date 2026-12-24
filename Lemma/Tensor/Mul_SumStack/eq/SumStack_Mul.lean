import Lemma.Nat.EqMul_0'0
import Lemma.Tensor.UFnSumStack.eq.SumStack_UFn.All_EqUFnAdd.EqUFn_0
open Nat Tensor


/--
attribute generated:
- [path](?lemma=Tensor.Mul_SumStack.eq.SumStack_Mul)
- [comm](?lemma=Tensor.SumStack_Mul.eq.Mul_SumStack)
-/
@[path, comm]
private lemma main
  [NonUnitalNonAssocSemiring α]
-- given
  (X : Fin n → Tensor α s)
  (A : Tensor α s) :
-- imply
  let S : Tensor α s := ∑ i < n, X[i]
  A * S = ∑ i < n, A * X[i] := by
-- proof
  simp
  apply UFnSumStack.eq.SumStack_UFn.All_EqUFnAdd.EqUFn_0.fin (f := fun X => A * X)
  ·
    apply EqMul_0'0
  ·
    simp [AddMulS.eq.Mul_Add]

@[path, comm]
private lemma ndarray
  [NonUnitalNonAssocSemiring α]
-- given
  (X : Fin n → NDArray α s)
  (A : NDArray α s) :
-- imply
  let S : NDArray α s := ([i : n] X[i]).sum 0
  A * S = ([i : n] A * X[i]).sum 0 := by
-- proof
  simp
  apply UFnSumStack.eq.SumStack_UFn.All_EqUFnAdd.EqUFn_0.ndarray_fin (f := fun X => A * X)
  ·
    apply ndarray_data_injective
    funext i
    exact EqMul_0'0
  ·
    intro P Q
    apply ndarray_data_injective
    funext i
    exact (AddMulS.eq.Mul_Add (A.data i) (P.data i) (Q.data i)).symm


-- created on 2026-07-22
-- updated on 2026-12-24
