import Lemma.Tensor.Sum.eq.SumStack_Select.of.GtLength
open Tensor


@[path]
private lemma main
  [AddMonoid α]
-- given
  (X : Tensor α s)
  (i : Fin s.length) :
-- imply
  X.sum i = ∑ k < s[i], X.select i k := by
-- proof
  apply Sum.eq.SumStack_Select.of.GtLength

@[path]
private lemma ndarray
  [AddMonoid α]
-- given
  (X : NDArray α s)
  (i : Fin s.length) :
-- imply
  X.sum i = ([k : s[i]] X.select i k).sum 0 := by
-- proof
  apply Sum.eq.SumStack_Select.of.GtLength.ndarray


-- created on 2026-07-22
-- updated on 2026-12-29
