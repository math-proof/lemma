import Lemma.Tensor.Matmul.as.Bmm
import Lemma.Tensor.ResizeUnsqueeze_Succ.as.UnsqueezeResize
import Lemma.Tensor.SEqReshapeS.of.SEq.Eq.Dvd
import Lemma.Tensor.SEqResize.of.Eq_Get
import Lemma.Tensor.SEqSelectS.of.SEq
import Lemma.Tensor.Unsqueeze.eq.Reshape
import Instance.LinearAlgebra.Matrix.Matmul
open Bool Tensor
set_option maxHeartbeats 250000


@[path]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (A : Tensor α [m, k'])
  (B : Tensor α [k]) :
-- imply
  A ⬝ᵥ B = (A ⬝ᵥ (B.unsqueeze 1)).select ⟨1, by simp [List.matmul_shape]⟩ ⟨0, by simp [List.matmul_shape, List.broadcast_shape]⟩ := by
-- proof
  simp [Dot.dot]
  simp [Tensor.einsum]
  apply EqCast.of.SEq.Eq (by simp [List.matmul_shape])
  apply SEqSelectS.of.SEq
  simp [Tensor.tensordot]
  apply SEq_Cast.of.SEq.Eq (by simp [List.broadcast_shape, List.matmul_shape])
  rw [Matmul.eq.Cast_Bmm]
  apply SEq_Cast.of.SEq.Eq (by simp [List.broadcast_shape])
  apply SEqBmmS.of.SEq.SEq (by rfl)
  symm
  if h_k : k' ≤ k then
    have := SEqResize.of.Eq_Get (by simp; grind) (B.unsqueeze 1) (i := ⟨0, by grind⟩) (n := k' ⊔ k)
    simp
    apply this.trans
    unfold unsqueeze
    apply SEqReshapeS.of.SEq.Eq.Dvd (by simp) (by grind)
    symm
    apply SEqResize_0.of.Eq_Get_0.GtLength_0 (by simp) (by grind)
  else
    have h_k : k' > k := by grind
    have := Reshape.eq.Unsqueeze (B.resize 0 (k' ⊔ k)) 1
    simp at this
    erw [this]
    apply ResizeUnsqueeze_Succ.as.UnsqueezeResize B ⟨0, by grind⟩

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (A : NDArray α [m, k'])
  (B : NDArray α [k]) :
-- imply
  A ⬝ᵥ B = (A ⬝ᵥ (B.unsqueeze 1)).select ⟨1, by simp [List.matmul_shape]⟩ ⟨0, by simp [List.matmul_shape, List.broadcast_shape]⟩ := by
-- proof
  simp [Dot.dot]
  simp [NDArray.einsum]
  apply EqCast.of.SEq.Eq (by simp [List.matmul_shape])
  apply SEqSelectS.of.SEq.ndarray
  simp [NDArray.tensordot]
  apply SEq_Cast.of.SEq.Eq (by simp [List.broadcast_shape, List.matmul_shape])
  rw [Matmul.eq.Cast_Bmm.ndarray]
  apply SEq_Cast.of.SEq.Eq (by simp [List.broadcast_shape])
  apply SEqBmmS.of.SEq.SEq.ndarray (SEq.of.Eq rfl)
  apply SEq.symm
  if h_k : k' ≤ k then
    have := SEqResize.of.Eq_Get.ndarray (by simp; grind) (B.unsqueeze 1) (i := ⟨0, by grind⟩) (n := k' ⊔ k)
    simp
    apply this.trans
    unfold NDArray.unsqueeze
    apply SEqReshapeS.of.SEq.Eq.Dvd.ndarray (by simp) (by grind)
    apply SEq.symm
    apply SEqResize_0.of.Eq_Get_0.GtLength_0.ndarray (by simp) (by grind)
  else
    have h_k : k' > k := by grind
    have := Reshape.eq.Unsqueeze.ndarray (B.resize 0 (k' ⊔ k)) 1
    simp at this
    erw [this]
    apply ResizeUnsqueeze_Succ.as.UnsqueezeResize.ndarray B ⟨0, by grind⟩


-- created on 2026-07-11
-- updated on 2026-12-25
