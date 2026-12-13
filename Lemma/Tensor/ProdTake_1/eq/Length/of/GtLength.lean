import Lemma.Tensor.ProdTake_1.eq.Length.of.GtLength_0
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.ProdTake_1.eq.Length.of.GtLength)
- [comm](?lemma=Tensor.Length.eq.ProdTake_1.of.GtLength)
-/
@[path, comm]
private lemma main
  {X : Tensor α s}
-- given
  (h : X.length > i) :
-- imply
  (s.take 1).prod = X.length := by
-- proof
  apply ProdTake_1.eq.Length.of.GtLength_0
  have := h
  omega

@[path, comm]
private lemma ndarray
  {X : NDArray α s}
-- given
  (h : X.length > i) :
-- imply
  (s.take 1).prod = X.length := by
-- proof
  apply ProdTake_1.eq.Length.of.GtLength_0.ndarray
  have := h
  omega


-- created on 2025-10-12
-- updated on 2026-12-13
