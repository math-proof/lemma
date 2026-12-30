import Lemma.Tensor.DotT.eq.Dot
import Lemma.Tensor.EqTT
import Lemma.Tensor.SEqDotS.of.SEq
open Bool Tensor


@[path]
private lemma main
  [CommMagma α] [AddCommMonoid α]
-- given
  (A : Tensor α [n])
  (X : Tensor α [m, n]) :
-- imply
  A ⬝ᵥ Xᵀ ≃ X ⬝ᵥ A := by
-- proof
  have hshape : [m, n].swap ([m, n].length - 2) ([m, n].length - 1) = [n, m] := by
    simp
  let XT : Tensor α [n, m] := cast (congrArg (Tensor α) hshape) Xᵀ
  apply (SEqDotS.of.SEq.left (SEqCast.of.Eq hshape Xᵀ) A).trans
  apply (SEq.of.Eq (DotT.eq.Dot XT A).symm).trans
  apply SEqDotS.of.SEq
  apply (TCast.as.T.of.Eq hshape Xᵀ).trans
  apply SEq.of.Eq
  apply EqTT

@[path]
private lemma ndarray
  [CommMagma α] [AddCommMonoid α]
-- given
  (A : NDArray α [n])
  (X : NDArray α [m, n]) :
-- imply
  A ⬝ᵥ X.T ≃ X ⬝ᵥ A := by
-- proof
  have hshape : [m, n].swap ([m, n].length - 2) ([m, n].length - 1) = [n, m] := by
    simp
  let XT : NDArray α [n, m] := cast (congrArg (NDArray α) hshape) X.T
  apply (SEqDotS.of.SEq.ndarray_left (SEqCast.of.Eq hshape X.T) A).trans
  apply (SEq.of.Eq (DotT.eq.Dot.ndarray XT A).symm).trans
  apply SEqDotS.of.SEq.ndarray
  apply (TCast.as.T.of.Eq.ndarray hshape X.T).trans
  apply SEq.of.Eq
  apply EqTT.ndarray


-- created on 2026-08-17
-- updated on 2026-12-30
