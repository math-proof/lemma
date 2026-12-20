import Lemma.Tensor.SEqSum.of.LeLength
import Lemma.Tensor.Length.of.SEq
open Tensor


@[path]
private lemma main
  [AddZeroClass α]
  {d : ℕ}
-- given
  (h : s.length ≤ d)
  (X : Tensor α s) :
-- imply
  (X.sum d).length = X.length := by
-- proof
  have := SEqSum.of.LeLength h X
  apply Length.of.SEq this

@[path]
private lemma ndarray
  [AddZeroClass α]
  {d : ℕ}
-- given
  (h : s.length ≤ d)
  (X : NDArray α s) :
-- imply
  (X.sum d).length = X.length := by
-- proof
  have := SEqSum.of.LeLength.ndarray h X
  apply Length.of.SEq.ndarray this


-- created on 2025-06-24
-- updated on 2026-12-20
