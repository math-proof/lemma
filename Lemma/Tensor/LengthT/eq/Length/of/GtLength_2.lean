import Lemma.Tensor.LengthTranspose.eq.Length.of.Gt_0.Gt_0
open Tensor


@[path]
private lemma main
-- given
  (h : s.length > 2)
  (X : Tensor α s) :
-- imply
  Xᵀ.length = X.length := by
-- proof
  unfold Tensor.T
  rw [LengthTranspose.eq.Length.of.Gt_0.Gt_0]
  have := h
  repeat grind

@[path]
private lemma ndarray
-- given
  (h : s.length > 2)
  (X : NDArray α s) :
-- imply
  X.T.length = X.length := by
-- proof
  unfold NDArray.T
  rw [LengthTranspose.eq.Length.of.Gt_0.Gt_0.ndarray]
  have := h
  repeat grind


-- created on 2026-07-04
-- updated on 2026-12-20
