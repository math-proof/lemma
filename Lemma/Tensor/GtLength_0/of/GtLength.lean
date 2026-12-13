import Lemma.Tensor.GtLength_0.of.GtLength_0
open Tensor Nat


@[path]
private lemma main
  {X : Tensor α s}
-- given
  (h : X.length > i) :
-- imply
  s.length > 0 := by
-- proof
  apply GtLength_0.of.GtLength_0 (Gt_0.of.Gt h)

@[path]
private lemma ndarray
  {X : NDArray α s}
-- given
  (h : X.length > i) :
-- imply
  s.length > 0 := by
-- proof
  apply GtLength_0.of.GtLength_0.ndarray (Gt_0.of.Gt h)


-- created on 2025-06-29
-- updated on 2026-12-13
