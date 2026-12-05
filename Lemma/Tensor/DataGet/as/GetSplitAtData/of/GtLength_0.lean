import Theorem.SEq.IffSEqS
import Theorem.SEq.SEq.Type
import Theorem.SEq.SEq.SEq
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Theorem.SEq.EqCastCongrArg_Left
import Theorem.NotSEq.NotSEq
import Theorem.NotHEq.NotHEq
import Lemma.Tensor.DataGet.eq.GetUnflattenData
import Lemma.Tensor.GtLength.of.GtLength_0
import Lemma.Tensor.GtLengthSplitAtData.of.GtLength_0
open Tensor List Vector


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


-- created on 2025-11-01
