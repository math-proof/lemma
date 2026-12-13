import Lemma.Tensor.LengthData.eq.Prod
open Tensor List


@[path]
private lemma main
-- given
  (h : s.length > 0)
  (X : Tensor α s):
-- imply
  X.data.length = s[0] * s.tail.prod := by
-- proof
  rw [LengthData.eq.Prod]
  rw [Prod.eq.Mul_ProdTail.of.GtLength_0 h]

@[path]
private lemma tensor
  {X : Tensor α s}
-- given
  (h : X.length > 0) :
-- imply
  have : s.length > 0 := GtLength_0.of.GtLength_0 h
  X.data.length = s[0] * s.tail.prod := by
-- proof
  intro h_length
  apply main h_length

@[path]
private lemma ndarray
-- given
  (h : s.length > 0)
  (X : NDArray α s):
-- imply
  X.data.length = s[0] * s.tail.prod := by
-- proof
  rw [LengthData.eq.Prod.ndarray]
  rw [Prod.eq.Mul_ProdTail.of.GtLength_0 h]

@[path]
private lemma ndarray_tensor
  {X : NDArray α s}
-- given
  (h : X.length > 0) :
-- imply
  have : s.length > 0 := GtLength_0.of.GtLength_0.ndarray h
  X.data.length = s[0] * s.tail.prod := by
-- proof
  intro h_length
  apply ndarray h_length


-- created on 2025-06-29
-- updated on 2026-12-13
