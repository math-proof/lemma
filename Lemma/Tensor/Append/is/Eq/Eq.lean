import Lemma.Tensor.Eq.is.EqDataS
import Def.Data.Tensor.Prod
import Lemma.Tensor.DataAppend.as.AppendDataS
import Lemma.Tensor.DataAppend.as.FlattenMap₂_CastS_SplitAtData
import Lemma.Bool.SEq.is.Eq
import Lemma.Bool.SEq.of.SEq.SEq
import Lemma.List.Eq.of.Append.Length
import Lemma.Vector.Eq.is.All_EqGetS
import Lemma.Vector.Eq.of.Flatten
import Lemma.Vector.EqFlattenSplitAt
import Lemma.Vector.Eq.is.ToList
import Lemma.Vector.GetMap₂.eq.BFnGetS
open Tensor Bool Vector List


/--
attribute generated:
- [path](?lemma=Tensor.Append.is.Eq.Eq)
- [comm](?lemma=Tensor.Append.is.Eq.Eq)
- [mp](?lemma=Tensor.Append.is.Eq.Eq)
- [mpr](?lemma=Tensor.Append.is.Eq.Eq)
-/
@[path, comm, mp, mpr]
private lemma main
  {A C : Tensor α (n :: s)}
  {B D : Tensor α (m :: s)} :
-- imply
  Tensor.vstack A B = Tensor.vstack C D ↔ A = C ∧ B = D := by
-- proof
  constructor
  ·
    intro h
    have hd : (Tensor.vstack A B).data = (Tensor.vstack C D).data :=
      (Tensor.Eq.is.EqDataS _ _).mp h
    have hAB := DataAppend.as.AppendDataS A B
    have hCD := DataAppend.as.AppendDataS C D
    have happ : A.data ++ B.data ≃ C.data ++ D.data :=
      hAB.symm.trans ((SEq.of.Eq hd).trans hCD)
    have heq : A.data ++ B.data = C.data ++ D.data := Eq.of.SEq happ
    have hval : A.data.toList ++ B.data.toList = C.data.toList ++ D.data.toList := by
      rw [← List.Vector.toList_append, ← List.Vector.toList_append, heq]
    have hlen : A.data.toList.length = C.data.toList.length := by
      simp [List.Vector.toList]
    constructor
    ·
      apply Eq.of.EqDataS
      exact Eq.of.ToList (Eq.of.Append.Length hlen hval)
    ·
      apply Eq.of.EqDataS
      exact Eq.of.ToList (Eq.of.Append.Length.drop hlen hval)
  ·
    intro ⟨h₀, h₁⟩
    rw [h₀, h₁]


-- created on 2020-08-28
-- updated on 2026-10-26
