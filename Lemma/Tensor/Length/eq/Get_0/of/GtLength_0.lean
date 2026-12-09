module
public import Lemma.Tensor.Length.eq.Get_0.of.Ne_Nil
open Tensor List


/--
attribute generated:
- [path](?lemma=Tensor.Length.eq.Get_0.of.GtLength_0)
- [comm](?lemma=Tensor.Get_0.eq.Length.of.GtLength_0)
-/
@[path, comm]
private lemma main
-- given
  (h : s.length > 0)
  (X : Tensor α s) :
-- imply
  X.length = s[0] := by
-- proof
  rw [Length.eq.Get_0.of.Ne_Nil ((Ne_Nil.is.GtLength_0 s).mpr h)]
  dsimp only [GetElem.getElem]

@[path, comm]
private lemma ndarray
-- given
  (h : s.length > 0)
  (X : NDArray α s) :
-- imply
  X.length = s[0] := by
-- proof
  cases s with
  | nil => simp at h
  | cons n rest => rfl


-- created on 2025-06-14
-- updated on 2026-12-09
