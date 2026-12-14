import Lemma.Tensor.DataGet.eq.GetUnflattenData
import Lemma.Tensor.GtLength.of.GtLength_0
import Lemma.Tensor.GtLengthSplitAtData.of.GtLength_0
open Tensor List Vector


/--
attribute generated:
- [path](?lemma=Tensor.DataGet.as.GetSplitAtData.of.GtLength_0)
- [fin](?lemma=Tensor.DataGet.as.GetSplitAtData.of.GtLength_0.fin)
- [cast](?lemma=Tensor.DataGet.eq.Cast_GetSplitAtData.of.GtLength_0)
- [cast.fin](?lemma=Tensor.DataGet.eq.Cast_GetSplitAtData.of.GtLength_0.fin)
-/
@[path, fin, cast, cast.fin]
private lemma main
  {s : List ℕ}
-- given
  (h : s.length > 0)
  (X : Tensor α s)
  (i : Fin s[0]) :
-- imply
  have := GtLength.of.GtLength_0 h X i
  X[i].data ≃ (X.data.splitAt 1)[i]'(GtLengthSplitAtData.of.GtLength_0 h X i) := by
-- proof
  match s with
  | [] =>
    contradiction
  | n :: s =>
    simp [GetElem.getElem]
    erw [GetSplitAt_1.eq.GetUnflatten.fin]
    erw [DataGet.eq.GetUnflattenData.fin]
    rfl

@[path]
private lemma ndarray
  {s : List ℕ}
-- given
  (h : s.length > 0)
  (X : NDArray α s)
  (i : Fin s[0]) :
-- imply
  have := GtLength.of.GtLength_0.ndarray h X i
  Function.SEq (X[i].data)
    ((Function.splitAt X.data 1)[i]'(GtLengthSplitAtData.of.GtLength_0.ndarray h X i)) := by
-- proof
  match s with
  | [] =>
    contradiction
  | n :: s =>
    simp [GetElem.getElem]
    erw [DataGet.eq.GetUnflattenData.ndarray]
    exact ⟨rfl, HEq.rfl⟩


-- created on 2025-11-01
-- updated on 2026-12-14
