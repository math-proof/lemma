import Def.Data.Tensor.Unsqueeze
import Def.Data.Tensor.Repeat
import Notation.Data.Tensor.Permute
import Lemma.Nat.EqMax.of.Lt
import Lemma.Tensor.Dot.eq.GetDotUnsqueeze_0
import Lemma.Tensor.SEqMulS.of.SEq.SEq
import Lemma.Tensor.SEqRepeatS.of.SEq.Val.Eq
import Lemma.Tensor.SEqResize.of.Eq_Get
import Lemma.Tensor.SEqSumS.of.SEq.Eq
import Lemma.Tensor.SEqTS.of.SEq
import Lemma.Tensor.SEqUnsqueezeS.of.SEq.Eq
import Def.Data.Tensor.Sum
import Instance.Data.Vector.Basic.Dot
open Bool Tensor Nat Vector


@[path]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (h : k' < k)
  (A : Tensor α [k'])
  (B : Tensor α [k, n]) :
-- imply
  let A' : Tensor α [k] := A.resize ⟨0, by grind⟩ k
  let A' : Tensor α [1, 1, k] := (A'.unsqueeze 0).unsqueeze 1
  let A' : Tensor α [1, n, k] := cast (congrArg (Tensor α) (by simp)) (A'.repeat ⟨1, by grind⟩ n)
  let B' : Tensor α [n, k] := Bᵀ
  let B' : Tensor α [1, n, k] := B'.unsqueeze 0
  let B' : Tensor α [1, n, k] := cast (congrArg (Tensor α) (by simp)) (B'.repeat ⟨0, by grind⟩ 1)
  A ⬝ᵥ B = ((A' * B').sum 2).get ⟨0, by grind⟩ := by
-- proof
  simp
  rw [Dot.eq.GetDotUnsqueeze_0]
  apply Eq.of.SEq
  apply SEqGetS.of.SEq.GtLength
  simp [Dot.dot]
  simp [Tensor.einsum]
  simp [Tensor.tensordot]
  apply SEqCast.of.SEq.Eq (by simp [matmul_shape])
  simp [Tensor.matmul, bmm]
  apply SEqCast.of.SEq.Eq (by simp [broadcast_shape])
  apply SEqSumS.of.SEq.Eq (by simp [broadcast_shape])
  apply SEqMulS.of.SEq.SEq
  ·
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp [broadcast_shape]) (by simp)
    apply SEqRepeatS.of.SEq.Val.Eq (by simp) (by simp [broadcast_shape])
    apply SEqCast.of.SEq.Eq (by simp [broadcast_shape])
    apply SEqUnsqueezeS.of.SEq.Eq _ (by simp [broadcast_shape])
    apply SEqCast.of.SEq.Eq (by simp [broadcast_shape])
    erw [EqMax.of.Lt h]
    apply ResizeUnsqueeze.as.UnsqueezeResize A ⟨0, by grind⟩
  ·
    apply SEqCast.of.SEq.Eq (by simp [broadcast_shape])
    apply SEq_Cast.of.SEq.Eq (by simp)
    apply SEqRepeatS.of.SEq.Val.Eq (by simp) (by simp [broadcast_shape])
    apply SEqUnsqueezeS.of.SEq.Eq _ (by simp [broadcast_shape])
    apply SEqCast.of.SEq.Eq (by simp [broadcast_shape])
    apply SEqTS.of.SEq
    apply SEqResize_0.of.Eq_Get_0.GtLength_0 (by simp) (by grind)


-- created on 2026-07-12
