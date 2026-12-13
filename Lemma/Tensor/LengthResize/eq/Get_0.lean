import Lemma.Tensor.LengthResize.eq.Length
open Tensor


@[path]
private lemma main
  [Zero α]
-- given
  (X : Tensor α s)
  (i : Fin s.length) :
-- imply
  have := i.isLt
  (X.resize i s[0]).length = s[0] := by
-- proof
  intro h_i
  rw [LengthResize.eq.Length X i]
  rw [Length.eq.Get_0.of.GtLength_0]

@[path]
private lemma ndarray
  [Zero α]
-- given
  (X : NDArray α s)
  (i : Fin s.length) :
-- imply
  have := i.isLt
  (X.resize i s[0]).length = s[0] := by
-- proof
  intro h_i
  rw [LengthResize.eq.Length.ndarray X i]
  rw [Length.eq.Get_0.of.GtLength_0.ndarray]


-- created on 2026-07-09
-- updated on 2026-12-13
