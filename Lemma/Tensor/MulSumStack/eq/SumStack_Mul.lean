import Lemma.Nat.EqMul0_0
import Lemma.Tensor.UFnSumStack.eq.SumStack_UFn.All_EqUFnAdd.EqUFn_0
open Nat Tensor
set_option maxHeartbeats 250000


/--
attribute generated:
- [path](?lemma=Tensor.MulSumStack.eq.SumStack_Mul)
- [comm](?lemma=Tensor.SumStack_Mul.eq.MulSumStack)
-/
@[path, comm]
private lemma main
  [NonUnitalNonAssocSemiring α]
-- given
  (X : Fin n → Tensor α s)
  (A : Tensor α s) :
-- imply
  let S : Tensor α s := ∑ i < n, X[i]
  S * A = ∑ i < n, X[i] * A := by
-- proof
  simp
  apply UFnSumStack.eq.SumStack_UFn.All_EqUFnAdd.EqUFn_0.fin (f := fun X => X * A)
  ·
    apply EqMul0_0
  ·
    simp [AddMulS.eq.MulAdd]

@[path, comm]
private lemma ndarray
  [NonUnitalNonAssocSemiring α]
-- given
  (X : Fin n → NDArray α s)
  (A : NDArray α s) :
-- imply
  let S : NDArray α s := ([i : n] X[i]).sum 0
  S * A = ([i : n] X[i] * A).sum 0 := by
-- proof
  simp
  apply UFnSumStack.eq.SumStack_UFn.All_EqUFnAdd.EqUFn_0.ndarray_fin (f := fun X => X * A)
  ·
    apply ndarray_data_injective
    funext i
    exact EqMul0_0
  ·
    intro P Q
    apply ndarray_data_injective
    funext i
    exact (AddMulS.eq.MulAdd (P.data i) (Q.data i) (A.data i)).symm


-- created on 2026-07-22
-- updated on 2026-12-24
