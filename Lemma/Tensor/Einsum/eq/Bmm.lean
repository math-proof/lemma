import Def.Tensor.Tensor_MatmulShape.Tensor
import Lemma.Tensor.Tensordot.eq.Bmm
import Lemma.Tensor.SEqBmmS.of.SEq.SEq
import Lemma.Tensor.SEqResize.of.Eq_Get
open Bool Nat Tensor


@[path]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (X : Tensor α [m, n])
  (Y : Tensor α [n, k]) :
-- imply
  X.einsum Y = X.bmm Y := by
-- proof
  unfold Tensor.einsum
  simp
  apply EqCast.of.SEq
  erw [Resize.eq.Cast.of.Eq_Get (i := ⟨0, by grind⟩) (by grind)]
  erw [Resize.eq.Cast.of.Eq_Get (i := ⟨1, by grind⟩) (by grind)]
  simp
  rw [Tensordot.eq.Bmm]
  apply SEqBmmS.of.SEq.SEq <;>
  ·
    repeat apply SEqCast.of.SEq.Eq (by simp)
    apply SEqCast.of.Eq
    simp [List.broadcast_shape]

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (X : NDArray α [m, n])
  (Y : NDArray α [n, k]) :
-- imply
  X.einsum Y = X.bmm Y := by
-- proof
  unfold NDArray.einsum
  simp
  apply EqCast.of.SEq
  erw [Resize.eq.Cast.of.Eq_Get.ndarray (i := ⟨0, by grind⟩) (by grind)]
  erw [Resize.eq.Cast.of.Eq_Get.ndarray (i := ⟨1, by grind⟩) (by grind)]
  simp
  rw [Tensordot.eq.Bmm.ndarray]
  apply SEqBmmS.of.SEq.SEq.ndarray <;>
  ·
    repeat apply SEqCast.of.SEq.Eq (by simp)
    apply SEqCast.of.Eq
    simp [List.broadcast_shape]


-- created on 2026-07-15
-- updated on 2026-12-30
