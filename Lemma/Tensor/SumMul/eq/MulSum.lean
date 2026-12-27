import Lemma.Tensor.Mul.eq.Mul_GetData_0
import Lemma.Tensor.Mul.eq.Mul_KeepdimTensorReplicateProdEraseIdx
import Lemma.Tensor.Mul.eq.Mul_TensorReplicate
import Lemma.Tensor.SumMul_Keepdim.eq.MulSum
open Tensor


@[path]
private lemma scalar
  [NonUnitalNonAssocSemiring α]
-- given
  (X : Tensor α s)
  (d : ℕ)
  (a : α) :
-- imply
  (X * a).sum d = X.sum d * a := by
-- proof
  rw [Mul.eq.Mul_KeepdimTensorReplicateProdEraseIdx]
  rw [SumMul_Keepdim.eq.MulSum]
  rw [Mul.eq.Mul_TensorReplicate]

@[path]
private lemma ndarray_scalar
  [NonUnitalNonAssocSemiring α]
-- given
  (X : NDArray α s)
  (d : ℕ)
  (a : α) :
-- imply
  (X * a).sum d = X.sum d * a := by
-- proof
  rw [Mul.eq.Mul_KeepdimTensorReplicateProdEraseIdx.ndarray]
  rw [SumMul_Keepdim.eq.MulSum.ndarray]
  rw [Mul.eq.Mul_TensorReplicate.ndarray]
  apply congrArg NDArray.mk
  funext i
  rfl

@[path]
private lemma main
  [NonUnitalNonAssocSemiring α]
-- given
  (X : Tensor α s)
  (n : Tensor α [])
  (d : ℕ) :
-- imply
  (X * n).sum d = X.sum d * n := by
-- proof
  rw [Mul.eq.Mul_GetData_0]
  rw [scalar]
  rw [← Mul.eq.Mul_GetData_0]

@[path]
private lemma ndarray
  [NonUnitalNonAssocSemiring α]
-- given
  (X : NDArray α s)
  (n : NDArray α [])
  (d : ℕ) :
-- imply
  (X * n).sum d = X.sum d * n := by
-- proof
  rw [Mul.eq.Mul_GetData_0.ndarray]
  rw [ndarray_scalar]
  rw [← Mul.eq.Mul_GetData_0.ndarray]


-- created on 2025-12-01
-- updated on 2026-12-27
