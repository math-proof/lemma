import Lemma.Tensor.SEqStack_Get.of.GtLength_0
open Bool List Tensor


@[path]
private lemma main
-- given
  (h : s.length > 0)
  (X : Tensor α s) :
-- imply
  [i < s[0]] X[i]'(GtLength.of.GtLength_0 h X i) = cast (by rw [EqConsGet_0Tail.GtLength_0 h]) X := by
-- proof
  apply Eq_Cast.of.SEq
  apply SEqStack_Get.of.GtLength_0 h

@[path]
private lemma ndarray
-- given
  (h : s.length > 0)
  (X : NDArray α s) :
-- imply
  [i : s[0]] X[i]'(GtLength.of.GtLength_0.ndarray h X i) = cast (by rw [EqConsGet_0Tail.GtLength_0 h]) X := by
-- proof
  apply Eq_Cast.of.SEq
  apply SEqStack_Get.of.GtLength_0.ndarray h


-- created on 2025-11-11
-- updated on 2026-12-22
