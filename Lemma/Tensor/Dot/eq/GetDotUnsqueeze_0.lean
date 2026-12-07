import Def.Data.Tensor.Unsqueeze
import Def.Data.Tensor.Reshape
import Def.Data.Tensor.Bmm
import Lemma.Tensor.GtLengthDot.of.LeLengthS.Ne_Nil
import Lemma.Tensor.Matmul.as.Bmm
import Lemma.Tensor.ResizeUnsqueeze.as.UnsqueezeResize
import Lemma.Tensor.Select_0.as.Get.of.GtGet_0.GtLength_0
import Lemma.Tensor.Unsqueeze.eq.Reshape
import Lemma.Tensor.LengthBmm.eq.Length
import Instance.Data.Vector.Basic.Dot
open Bool Tensor


@[path]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (A : Tensor α [k'])
  (B : Tensor α [k, n]) :
-- imply
  A ⬝ᵥ B = ((A.unsqueeze 0) ⬝ᵥ B).get ⟨0, GtLengthDot.of.LeLengthS.Ne_Nil (by grind) (by grind) _ _ (i := ⟨0, by simp⟩)⟩ := by
-- proof
  simp [Dot.dot]
  simp [Tensor.einsum]
  apply EqCast.of.SEq.Eq (by simp [matmul_shape])
  erw [Select_0.eq.Cast_Get.of.GtGet_0.GtLength_0 (by grind) (by grind)]
  apply SEqCast.of.SEq.Eq (by simp)
  apply SEqGetS.of.SEq.GtLength (by
    rw [LengthBmm.eq.Length]
    simp [Tensor.length])
  simp [Tensor.tensordot]
  apply SEq_Cast.of.SEq.Eq (by simp [broadcast_shape, matmul_shape])
  rw [Matmul.eq.Cast_Bmm]
  apply SEq_Cast.of.SEq.Eq (by simp [broadcast_shape])
  apply SEqBmmS.of.SEq.SEq _ (by rfl)
  have := Reshape.eq.Unsqueeze (A.resize 0 (k' ⊔ k)) 0
  simp at this
  erw [this]
  apply UnsqueezeResize.as.ResizeUnsqueeze A ⟨0, by grind⟩


-- created on 2026-07-10
-- updated on 2026-12-07
