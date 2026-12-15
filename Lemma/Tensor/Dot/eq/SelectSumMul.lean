import Def.Data.Tensor.Unsqueeze
import Def.Data.Tensor.Repeat
import Lemma.Nat.EqMax
import Lemma.Nat.EqMax.of.Lt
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
import Def.Data.Tensor.Sum
import Instance.Data.Vector.Basic.Dot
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
  apply SEqCast.of.SEq.Eq (by simp [matmul_shape])
  simp [matmul, bmm]
  apply SEqCast.of.SEq.Eq (by simp [broadcast_shape])
  apply SEqSumS.of.SEq.Eq (by simp [broadcast_shape])
  apply SEqMulS.of.SEq.SEq
  ·
    apply SEqCast.of.SEq.Eq (by simp [broadcast_shape])
    rw [Repeat.eq.Cast]
    apply SEqUnsqueezeS.of.SEq.Eq _ (by simp [broadcast_shape])
    apply SEqResize.of.Eq_Get (i := ⟨1, by grind⟩) (by simp)
  ·
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp [broadcast_shape]) (by simp)
    apply SEqRepeatS.of.SEq.Val.Eq (by simp) (by simp [broadcast_shape])
    apply SEqUnsqueezeS.of.SEq.Eq _ (by simp [broadcast_shape])
    apply SEqCast.of.SEq.Eq (by simp [broadcast_shape])
    erw [Resize_0.eq.Cast.of.Eq_Get_0.GtLength_0 (by simp) (by grind)]
    erw [TCast.eq.Cast_T.of.Eq (by simp [broadcast_shape])]
    apply SEqCast.of.SEq.Eq (by simp [broadcast_shape])
    rw [Tensor.TCast.eq.Cast_T.of.Eq (by simp)]
    apply SEqCast.of.SEq.Eq (by simp)
    erw [Tensor.TCast.eq.Cast_T.of.Eq (by simp)]
    apply SEqCast.of.SEq.Eq (by simp)
    erw [TUnsqueeze.eq.Unsqueeze]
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
  apply SEqCast.of.SEq.Eq (by simp [matmul_shape])
  simp [matmul, bmm]
  apply SEqCast.of.SEq.Eq (by simp [broadcast_shape])
  apply SEqSumS.of.SEq.Eq (by simp [broadcast_shape])
  apply SEqMulS.of.SEq.SEq
  ·
    apply SEqCast.of.SEq.Eq (by simp [broadcast_shape])
    rw [Repeat.eq.Cast]
    apply SEqUnsqueezeS.of.SEq.Eq _ (by simp [broadcast_shape])
    rfl
  ·
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp [broadcast_shape]) (by simp)
    apply SEqRepeatS.of.SEq.Val.Eq (by simp) (by simp [broadcast_shape])
    apply SEqUnsqueezeS.of.SEq.Eq _ (by simp [broadcast_shape])
    apply SEqCast.of.SEq.Eq (by simp [broadcast_shape])
    erw [TCast.eq.Cast_T.of.Eq (by simp [broadcast_shape])]
    apply SEqCast.of.SEq.Eq (by simp [broadcast_shape])
    apply (SEqTS.of.SEq (ResizeCast.as.Resize.of.Eq (by simp) (B.unsqueeze 1) ⟨0, by grind⟩ (k ⊔ k'))).trans
    apply (SEqTS.of.SEq (ResizeUnsqueeze_Succ.as.UnsqueezeResize B ⟨0, by grind⟩ (k ⊔ k'))).trans
    apply TUnsqueeze_Length.as.Unsqueeze


-- created on 2026-07-11
-- updated on 2026-10-26
