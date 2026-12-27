import Lemma.Tensor.Div.eq.Div_GetData_0
import Lemma.Tensor.Div.eq.Div_KeepdimTensorReplicateProdEraseIdx
import Lemma.Tensor.Div.eq.Div_TensorReplicate
import Lemma.Tensor.SumDiv_Keepdim.eq.DivSum
open Tensor


@[path]
private lemma scalar
  [DivisionSemiring α]
-- given
  (X : Tensor α s)
  (d : ℕ)
  (a : α) :
-- imply
  (X / a).sum d = X.sum d / a := by
-- proof
  rw [Div.eq.Div_KeepdimTensorReplicateProdEraseIdx]
  rw [SumDiv_Keepdim.eq.DivSum]
  rw [Div.eq.Div_TensorReplicate]

@[path]
private lemma ndarray_scalar
  [DivisionSemiring α]
-- given
  (X : NDArray α s)
  (d : ℕ)
  (a : α) :
-- imply
  (X / a).sum d = X.sum d / a := by
-- proof
  rw [Div.eq.Div_KeepdimTensorReplicateProdEraseIdx.ndarray]
  rw [SumDiv_Keepdim.eq.DivSum.ndarray]
  rw [Div.eq.Div_TensorReplicate.ndarray]
  apply congrArg NDArray.mk
  funext i
  rfl

@[path]
private lemma main
  [DivisionSemiring α]
-- given
  (X : Tensor α s)
  (n : Tensor α [])
  (d : ℕ) :
-- imply
  (X / n).sum d = X.sum d / n := by
-- proof
  rw [Div.eq.Div_GetData_0]
  apply scalar

@[path]
private lemma ndarray
  [DivisionSemiring α]
-- given
  (X : NDArray α s)
  (n : NDArray α [])
  (d : ℕ) :
-- imply
  (X / n).sum d = X.sum d / n := by
-- proof
  rw [Div.eq.Div_GetData_0.ndarray]
  apply ndarray_scalar


-- created on 2025-09-21
-- updated on 2026-12-27
