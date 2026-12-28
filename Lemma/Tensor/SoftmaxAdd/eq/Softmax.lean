import Lemma.Tensor.Add.eq.Add_KeepdimTensorReplicateProdEraseIdx
import Lemma.Tensor.SoftmaxAdd_Keepdim.eq.Softmax
open Tensor


@[path]
private lemma main
  [ExpRing α]
-- given
  (X : Tensor α s)
  (δ : α)
  (d : ℕ) :
-- imply
  (X + δ).softmax d = X.softmax d := by
-- proof
  rw [Add.eq.Add_KeepdimTensorReplicateProdEraseIdx X δ d]
  apply SoftmaxAdd_Keepdim.eq.Softmax

@[path]
private lemma ndarray
  [ExpRing α]
-- given
  (X : NDArray α s)
  (δ : α)
  (d : ℕ) :
-- imply
  (X + δ).softmax d = X.softmax d := by
-- proof
  rw [Add.eq.Add_KeepdimTensorReplicateProdEraseIdx.ndarray X δ d]
  apply SoftmaxAdd_Keepdim.eq.Softmax.ndarray


-- created on 2021-01-05
-- updated on 2026-12-28
