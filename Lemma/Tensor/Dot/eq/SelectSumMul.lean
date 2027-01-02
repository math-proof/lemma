import Lemma.Tensor.Dot.eq.SelectDot_Unsqueeze_1
import Lemma.Tensor.SEqMulS.of.SEq.SEq
import Lemma.Tensor.SEqRepeatS.of.SEq.Val.Eq
import Lemma.Tensor.SEqRepeat
import Lemma.Tensor.SEqSumS.of.SEq.Eq
import Lemma.Tensor.SEqUnsqueezeS.of.SEq.Eq
import Lemma.Tensor.ResizeCast.as.Resize.of.Eq
import Lemma.Tensor.SEqTS.of.SEq
import Lemma.Tensor.TCast.as.T.of.Eq
import Lemma.Tensor.TUnsqueeze.eq.Unsqueeze
import Def.Tensor.Tensor_Set.Nat.FinLength
open Bool Nat Tensor Vector


@[path]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (A : Tensor α [m, k])
  (B : Tensor α [k]) :
-- imply
  let A' : Tensor α [m, 1, k] := A.unsqueeze 1
  let B' : Tensor α [1, 1, k] := (B.unsqueeze 0).unsqueeze 0
  let B' : Tensor α [m, 1, k] := cast (congrArg (Tensor α) (by simp)) (B'.repeat ⟨0, by grind⟩ m)
  A ⬝ᵥ B = ((A' * B').sum 2).select ⟨1, by simp⟩ ⟨0, by simp⟩ := by
-- proof
  rw [Dot.eq.SelectDot_Unsqueeze_1]
  apply Eq.of.SEq
  apply SEqSelectS.of.SEq
  simp [Dot.dot]
  simp [einsum]
  simp [tensordot]
  apply SEqCast.of.SEq.Eq (by simp [List.matmul_shape])
  simp [matmul, bmm]
  apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
  apply SEqSumS.of.SEq.Eq (by simp [List.broadcast_shape])
  apply SEqMulS.of.SEq.SEq
  ·
    apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
    rw [Repeat.eq.Cast]
    apply SEqUnsqueezeS.of.SEq.Eq _ (by simp [List.broadcast_shape])
    apply SEqResize.of.Eq_Get (i := ⟨1, by grind⟩) (by simp)
  ·
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp [List.broadcast_shape]) (by simp)
    apply SEqRepeatS.of.SEq.Val.Eq (by simp) (by simp [List.broadcast_shape])
    apply SEqUnsqueezeS.of.SEq.Eq _ (by simp [List.broadcast_shape])
    apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
    erw [Resize_0.eq.Cast.of.Eq_Get_0.GtLength_0 (by simp) (by grind)]
    erw [TCast.eq.Cast_T.of.Eq (by simp [List.broadcast_shape])]
    apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
    rw [Tensor.TCast.eq.Cast_T.of.Eq (by simp)]
    apply SEqCast.of.SEq.Eq (by simp)
    erw [Tensor.TCast.eq.Cast_T.of.Eq (by simp)]
    apply SEqCast.of.SEq.Eq (by simp)
    erw [TUnsqueeze.eq.Unsqueeze]
    rfl

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (A : NDArray α [m, k])
  (B : NDArray α [k]) :
-- imply
  let A' : NDArray α [m, 1, k] := A.unsqueeze 1
  let B' : NDArray α [1, 1, k] := (B.unsqueeze 0).unsqueeze 0
  let B' : NDArray α [m, 1, k] :=
    cast (congrArg (NDArray α) (by simp)) (B'.repeat ⟨0, by grind⟩ m)
  A ⬝ᵥ B = ((A' * B').sum 2).select ⟨1, by simp⟩ ⟨0, by simp⟩ := by
-- proof
  rw [Dot.eq.SelectDot_Unsqueeze_1.ndarray]
  apply Eq.of.SEq
  apply SEqSelectS.of.SEq.ndarray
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
    apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
    rw [Repeat.eq.Cast.ndarray]
    apply SEqUnsqueezeS.of.SEq.Eq.ndarray _ (by simp [List.broadcast_shape])
    apply SEqResize.of.Eq_Get.ndarray (i := ⟨1, by grind⟩) (by simp)
  ·
    apply SEqDataS.of.SEq.ndarray
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp [List.broadcast_shape]) (by simp)
    apply SEqRepeatS.of.SEq.Val.Eq.ndarray (by simp) (by simp [List.broadcast_shape])
    apply SEqUnsqueezeS.of.SEq.Eq.ndarray _ (by simp [List.broadcast_shape])
    apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
    erw [Resize_0.eq.Cast.of.Eq_Get_0.GtLength_0.ndarray (by simp) (by grind)]
    erw [TCast.eq.Cast_T.of.Eq.ndarray (by simp [List.broadcast_shape])]
    apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
    rw [TCast.eq.Cast_T.of.Eq.ndarray (by simp)]
    apply SEqCast.of.SEq.Eq (by simp)
    erw [TCast.eq.Cast_T.of.Eq.ndarray (by simp)]
    apply SEqCast.of.SEq.Eq (by simp)
    erw [TUnsqueeze.eq.Unsqueeze.ndarray]
    rfl

@[path]
private lemma resize
  [Mul α] [Add α] [Zero α]
-- given
  (A : Tensor α [m, k])
  (B : Tensor α [k']) :
-- imply
  let k := k ⊔ k'
  let A' : Tensor α [m, k] := A.resize 1 k
  let A' : Tensor α [m, 1, k] := A'.unsqueeze 1
  let B' : Tensor α [k] := B.resize 0 k
  let B' : Tensor α [1, 1, k] := (B'.unsqueeze 0).unsqueeze 0
  let B' : Tensor α [m, 1, k] := cast (congrArg (Tensor α) (by simp)) (B'.repeat ⟨0, by grind⟩ m)
  A ⬝ᵥ B = ((A' * B').sum 2).select ⟨1, by simp⟩ ⟨0, by simp⟩ := by
-- proof
  rw [Dot.eq.SelectDot_Unsqueeze_1]
  apply Eq.of.SEq
  apply SEqSelectS.of.SEq
  simp [Dot.dot]
  simp [einsum]
  simp [tensordot]
  apply SEqCast.of.SEq.Eq (by simp [List.matmul_shape])
  simp [matmul, bmm]
  apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
  apply SEqSumS.of.SEq.Eq (by simp [List.broadcast_shape])
  apply SEqMulS.of.SEq.SEq
  ·
    apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
    rw [Repeat.eq.Cast]
    apply SEqUnsqueezeS.of.SEq.Eq _ (by simp [List.broadcast_shape])
    rfl
  ·
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp [List.broadcast_shape]) (by simp)
    apply SEqRepeatS.of.SEq.Val.Eq (by simp) (by simp [List.broadcast_shape])
    apply SEqUnsqueezeS.of.SEq.Eq _ (by simp [List.broadcast_shape])
    apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
    erw [TCast.eq.Cast_T.of.Eq (by simp [List.broadcast_shape])]
    apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
    apply (SEqTS.of.SEq (ResizeCast.as.Resize.of.Eq (by simp) (B.unsqueeze 1) ⟨0, by grind⟩ (k ⊔ k'))).trans
    apply (SEqTS.of.SEq (ResizeUnsqueeze_Succ.as.UnsqueezeResize B ⟨0, by grind⟩ (k ⊔ k'))).trans
    apply TUnsqueeze_Length.as.Unsqueeze

@[path]
private lemma ndarray_resize
  [Mul α] [Add α] [Zero α]
-- given
  (A : NDArray α [m, k])
  (B : NDArray α [k']) :
-- imply
  let k := k ⊔ k'
  let A' : NDArray α [m, k] := A.resize 1 k
  let A' : NDArray α [m, 1, k] := A'.unsqueeze 1
  let B' : NDArray α [k] := B.resize 0 k
  let B' : NDArray α [1, 1, k] := (B'.unsqueeze 0).unsqueeze 0
  let B' : NDArray α [m, 1, k] :=
    cast (congrArg (NDArray α) (by simp)) (B'.repeat ⟨0, by grind⟩ m)
  A ⬝ᵥ B = ((A' * B').sum 2).select ⟨1, by simp⟩ ⟨0, by simp⟩ := by
-- proof
  rw [Dot.eq.SelectDot_Unsqueeze_1.ndarray]
  apply Eq.of.SEq
  apply SEqSelectS.of.SEq.ndarray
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
    apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
    rw [Repeat.eq.Cast.ndarray]
    apply SEqUnsqueezeS.of.SEq.Eq.ndarray _ (by simp [List.broadcast_shape])
    apply SEq.rfl
  ·
    apply SEqDataS.of.SEq.ndarray
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp [List.broadcast_shape]) (by simp)
    apply SEqRepeatS.of.SEq.Val.Eq.ndarray (by simp) (by simp [List.broadcast_shape])
    apply SEqUnsqueezeS.of.SEq.Eq.ndarray _ (by simp [List.broadcast_shape])
    apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
    erw [TCast.eq.Cast_T.of.Eq.ndarray (by simp [List.broadcast_shape])]
    apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
    apply (SEqTS.of.SEq.ndarray
      (ResizeCast.as.Resize.of.Eq.ndarray (by simp) (B.unsqueeze 1) ⟨0, by grind⟩ (k ⊔ k'))).trans
    apply (SEqTS.of.SEq.ndarray
      (ResizeUnsqueeze_Succ.as.UnsqueezeResize.ndarray B ⟨0, by grind⟩ (k ⊔ k'))).trans
    apply TUnsqueeze_Length.as.Unsqueeze.ndarray


-- created on 2026-07-11
-- updated on 2026-12-25
