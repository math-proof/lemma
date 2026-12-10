import Instance.Data.Tensor.Defs.Part2
import Lemma.Tensor.Length.eq.Get_0.of.GtLength_0
open Tensor


@[path]
private lemma main
  [Mul α]
-- given
  (h : s.length > 0)
  (X Y : Tensor α s) :
-- imply
  (X * Y).length = X.length := by
-- proof
  repeat rw [Length.eq.Get_0.of.GtLength_0 h]

@[path]
private lemma ndarray
  [Mul α]
-- given
  (h : s.length > 0)
  (X Y : NDArray α s) :
-- imply
  (X * Y).length = X.length := by
-- proof
  repeat rw [Length.eq.Get_0.of.GtLength_0.ndarray h]


-- created on 2026-07-04
-- updated on 2026-12-10
