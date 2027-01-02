import Lemma.Tensor.Dot.eq.GetDotUnsqueeze_0
import Lemma.Tensor.SEqMulS.of.SEq.SEq
import Lemma.Tensor.SEqRepeatS.of.SEq.Val.Eq
import Lemma.Tensor.SEqResize.of.Eq_Get
import Lemma.Tensor.SEqSumS.of.SEq.Eq
import Lemma.Tensor.SEqTS.of.SEq
import Lemma.Tensor.SEqUnsqueezeS.of.SEq.Eq
import Def.Tensor.Tensor_Set.Nat.FinLength
open Bool Nat Tensor Vector


@[path]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (A : Tensor α [k])
  (B : Tensor α [k, n]) :
-- imply
  let A' : Tensor α [1, 1, k] := (A.unsqueeze 0).unsqueeze 1
  let A' : Tensor α [1, n, k] := cast (congrArg (Tensor α) (by simp)) (A'.repeat ⟨1, by grind⟩ n)
  let B' : Tensor α [n, k] := Bᵀ
  let B' : Tensor α [1, n, k] := B'.unsqueeze 0
  let B' : Tensor α [1, n, k] := cast (congrArg (Tensor α) (by simp)) (B'.repeat ⟨0, by grind⟩ 1)
  A ⬝ᵥ B = ((A' * B').sum 2).get ⟨0, by rw [LengthSum.eq.Length.of.Gt_0.GtLength (by simp) (by simp)]; simp [Tensor.length]⟩ := by
-- proof
  rw [Dot.eq.GetDotUnsqueeze_0]
  apply Eq.of.SEq
  apply SEqGetS.of.SEq.GtLength
  simp [Dot.dot]
  simp [Tensor.einsum]
  simp [Tensor.tensordot]
  apply SEqCast.of.SEq.Eq (by simp [List.matmul_shape])
  simp [Tensor.matmul, bmm]
  apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
  apply SEqSumS.of.SEq.Eq (by simp [List.broadcast_shape])
  apply SEqMulS.of.SEq.SEq
  ·
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp [List.broadcast_shape]) (by simp)
    apply SEqRepeatS.of.SEq.Val.Eq (by simp) (by simp [List.broadcast_shape])
    apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
    apply SEqUnsqueezeS.of.SEq.Eq _ (by simp [List.broadcast_shape])
    apply SEqResize.of.Eq_Get (i := ⟨1, by grind⟩) (by simp)
  ·
    apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
    apply SEq_Cast.of.SEq.Eq (by simp)
    apply SEqRepeatS.of.SEq.Val.Eq (by simp) (by simp [List.broadcast_shape])
    apply SEqUnsqueezeS.of.SEq.Eq _ (by simp [List.broadcast_shape])
    apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
    apply SEqTS.of.SEq
    apply SEqResize_0.of.Eq_Get_0.GtLength_0 (by simp)
    simp

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (A : NDArray α [k])
  (B : NDArray α [k, n]) :
-- imply
  let A' : NDArray α [1, 1, k] := (A.unsqueeze 0).unsqueeze 1
  let A' : NDArray α [1, n, k] :=
    cast (congrArg (NDArray α) (by simp)) (A'.repeat ⟨1, by grind⟩ n)
  let B' : NDArray α [n, k] := B.T
  let B' : NDArray α [1, n, k] := B'.unsqueeze 0
  let B' : NDArray α [1, n, k] :=
    cast (congrArg (NDArray α) (by simp)) (B'.repeat ⟨0, by grind⟩ 1)
  A ⬝ᵥ B = ((A' * B').sum 2).get ⟨0, by rw [LengthSum.eq.Length.of.Gt_0.GtLength.ndarray (by simp) (by simp)]; simp [NDArray.length]⟩ := by
-- proof
  rw [Dot.eq.GetDotUnsqueeze_0.ndarray]
  apply Eq.of.SEq
  apply SEqGetS.of.SEq.GtLength.ndarray
  simp [Dot.dot]
  simp [NDArray.einsum]
  simp [NDArray.tensordot]
  apply SEqCast.of.SEq.Eq (by simp [List.matmul_shape])
  simp [NDArray.matmul, NDArray.bmm]
  apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
  apply SEqSumS.of.SEq.Eq.ndarray (by simp [List.broadcast_shape])
  apply SEq.of.SEqDataS.Eq.ndarray (by simp [List.broadcast_shape])
  apply SEqMulS.of.SEq.SEq.ndarray
  ·
    apply SEqDataS.of.SEq.ndarray
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp [List.broadcast_shape]) (by simp)
    apply SEqRepeatS.of.SEq.Val.Eq.ndarray (by simp) (by simp [List.broadcast_shape])
    apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
    apply SEqUnsqueezeS.of.SEq.Eq.ndarray _ (by simp [List.broadcast_shape])
    apply SEqResize.of.Eq_Get.ndarray (i := ⟨1, by grind⟩) (by simp)
  ·
    apply SEqDataS.of.SEq.ndarray
    apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
    apply SEq_Cast.of.SEq.Eq (by simp)
    apply SEqRepeatS.of.SEq.Val.Eq.ndarray (by simp) (by simp [List.broadcast_shape])
    apply SEqUnsqueezeS.of.SEq.Eq.ndarray _ (by simp [List.broadcast_shape])
    apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
    apply SEqTS.of.SEq.ndarray
    apply SEqResize_0.of.Eq_Get_0.GtLength_0.ndarray (by simp)
    simp

@[path]
private lemma resize
  [Mul α] [Add α] [Zero α]
-- given
  (A : Tensor α [k])
  (B : Tensor α [k', n]) :
-- imply
  let k := k ⊔ k'
  let A' : Tensor α [k] := A.resize ⟨0, by grind⟩ k
  let A' : Tensor α [1, 1, k] := (A'.unsqueeze 0).unsqueeze 1
  let A' : Tensor α [1, n, k] := cast (congrArg (Tensor α) (by simp)) (A'.repeat ⟨1, by grind⟩ n)
  let B' : Tensor α [k, n] := B.resize ⟨0, by grind⟩ k
  let B' : Tensor α [n, k] := B'ᵀ
  let B' : Tensor α [1, n, k] := B'.unsqueeze 0
  let B' : Tensor α [1, n, k] := cast (congrArg (Tensor α) (by simp)) (B'.repeat ⟨0, by grind⟩ 1)
  A ⬝ᵥ B = ((A' * B').sum 2).get ⟨0, by rw [LengthSum.eq.Length.of.Gt_0.GtLength (by simp) (by simp)]; simp [Tensor.length]⟩ := by
-- proof
  rw [Dot.eq.GetDotUnsqueeze_0]
  simp
  apply Eq.of.SEq
  apply SEqGetS.of.SEq.GtLength
  simp [Dot.dot]
  simp [Tensor.einsum]
  simp [Tensor.tensordot]
  apply SEqCast.of.SEq.Eq (by simp [List.matmul_shape])
  simp [Tensor.matmul, bmm]
  apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
  apply SEqSumS.of.SEq.Eq (by simp [List.broadcast_shape])
  apply SEqMulS.of.SEq.SEq
  ·
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp [List.broadcast_shape]) (by simp)
    apply SEqRepeatS.of.SEq.Val.Eq (by simp) (by simp [List.broadcast_shape])
    apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
    apply SEqUnsqueezeS.of.SEq.Eq _ (by simp [List.broadcast_shape])
    apply ResizeUnsqueeze.as.UnsqueezeResize A ⟨0, by grind⟩
  ·
    apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
    apply SEq_Cast.of.SEq.Eq (by simp)
    apply SEqRepeatS.of.SEq.Val.Eq (by simp) (by simp [List.broadcast_shape])
    apply SEqUnsqueezeS.of.SEq.Eq _ (by simp [List.broadcast_shape])
    apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
    apply SEqTS.of.SEq
    apply SEq.of.Eq
    rfl

@[path]
private lemma ndarray_resize
  [Mul α] [Add α] [Zero α]
-- given
  (A : NDArray α [k])
  (B : NDArray α [k', n]) :
-- imply
  let k := k ⊔ k'
  let A' : NDArray α [k] := A.resize ⟨0, by grind⟩ k
  let A' : NDArray α [1, 1, k] := (A'.unsqueeze 0).unsqueeze 1
  let A' : NDArray α [1, n, k] :=
    cast (congrArg (NDArray α) (by simp)) (A'.repeat ⟨1, by grind⟩ n)
  let B' : NDArray α [k, n] := B.resize ⟨0, by grind⟩ k
  let B' : NDArray α [n, k] := B'.T
  let B' : NDArray α [1, n, k] := B'.unsqueeze 0
  let B' : NDArray α [1, n, k] :=
    cast (congrArg (NDArray α) (by simp)) (B'.repeat ⟨0, by grind⟩ 1)
  A ⬝ᵥ B = ((A' * B').sum 2).get ⟨0, by rw [LengthSum.eq.Length.of.Gt_0.GtLength.ndarray (by simp) (by simp)]; simp [NDArray.length]⟩ := by
-- proof
  rw [Dot.eq.GetDotUnsqueeze_0.ndarray]
  simp
  apply Eq.of.SEq
  apply SEqGetS.of.SEq.GtLength.ndarray
  simp [Dot.dot]
  simp [NDArray.einsum]
  simp [NDArray.tensordot]
  apply SEqCast.of.SEq.Eq (by simp [List.matmul_shape])
  simp [NDArray.matmul, NDArray.bmm]
  apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
  apply SEqSumS.of.SEq.Eq.ndarray (by simp [List.broadcast_shape])
  apply SEq.of.SEqDataS.Eq.ndarray (by simp [List.broadcast_shape])
  apply SEqMulS.of.SEq.SEq.ndarray
  ·
    apply SEqDataS.of.SEq.ndarray
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp [List.broadcast_shape]) (by simp)
    apply SEqRepeatS.of.SEq.Val.Eq.ndarray (by simp) (by simp [List.broadcast_shape])
    apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
    apply SEqUnsqueezeS.of.SEq.Eq.ndarray _ (by simp [List.broadcast_shape])
    apply ResizeUnsqueeze.as.UnsqueezeResize.ndarray A ⟨0, by grind⟩
  ·
    apply SEqDataS.of.SEq.ndarray
    apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
    apply SEq_Cast.of.SEq.Eq (by simp)
    apply SEqRepeatS.of.SEq.Val.Eq.ndarray (by simp) (by simp [List.broadcast_shape])
    apply SEqUnsqueezeS.of.SEq.Eq.ndarray _ (by simp [List.broadcast_shape])
    apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
    apply SEqTS.of.SEq.ndarray
    apply SEq.of.Eq
    rfl


-- created on 2026-07-11
-- updated on 2026-12-25
