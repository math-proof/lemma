import Lemma.Tensor.Sum.eq.Sum_Select.of.GtLength
open Tensor


@[path]
private lemma main
  [AddCommMonoid α]
-- given
  (X : Tensor α s)
  (i : Fin s.length) :
-- imply
  X.sum i = ∑ k : Fin s[i], X.select i k := by
-- proof
  apply Sum.eq.Sum_Select.of.GtLength

@[path]
private lemma ndarray
  [AddCommMonoid α]
-- given
  (X : NDArray α s)
  (i : Fin s.length) :
-- imply
  X.sum i = ∑ k : Fin s[i], X.select i k := by
-- proof
  apply Sum.eq.Sum_Select.of.GtLength.ndarray


-- created on 2025-11-06
-- updated on 2026-12-26
