import Lemma.Tensor.LengthRepeat.eq.Length.of.GtVal_0
open Tensor


@[path]
private lemma main
  {d : Fin s.length}
-- given
  (h : d.val > 0)
  (X : Tensor α s)
  (n : ℕ) :
-- imply
  (X.repeat d n).length = s[0] := by
-- proof
  rw [LengthRepeat.eq.Length.of.GtVal_0 h]
  rw [Length.eq.Get_0.of.GtLength_0]

@[path]
private lemma ndarray
  {d : Fin s.length}
-- given
  (h : d.val > 0)
  (X : NDArray α s)
  (n : ℕ) :
-- imply
  (X.repeat d n).length = s[0] := by
-- proof
  rw [LengthRepeat.eq.Length.of.GtVal_0.ndarray h]
  rw [Length.eq.Get_0.of.GtLength_0.ndarray]


-- created on 2025-07-05
-- updated on 2026-12-13
