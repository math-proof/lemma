import Lemma.Tensor.SEqSum.of.LeLength
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.Sum.as.Sum.of.LeLength)
- [cast](?lemma=Tensor.Sum.eq.Cast_Sum.of.LeLength)
-/
@[path, cast]
private lemma main
  [AddZeroClass α]
  {d : ℕ}
-- given
  (h : s.length ≤ d)
  (X : Tensor α s) :
-- imply
  X.sum d ≃ X := by
-- proof
  apply SEqSum.of.LeLength h

@[path, cast]
private lemma ndarray
  [AddZeroClass α]
  {d : ℕ}
-- given
  (h : s.length ≤ d)
  (X : NDArray α s) :
-- imply
  X.sum d ≃ X := by
-- proof
  apply SEqSum.of.LeLength.ndarray h


-- created on 2025-11-28
-- updated on 2026-12-20
