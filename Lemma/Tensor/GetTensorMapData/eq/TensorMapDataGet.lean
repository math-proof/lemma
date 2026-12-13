import Lemma.Tensor.LengthTensorMapData.eq.Length
import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Tensor.ProdTake_1.eq.Length.of.GtLength_0
import Lemma.Vector.GetCast_Map.eq.UFnGet.of.Eq.Lt
import Lemma.Vector.GetSplitAt_1.eq.GetUnflattenCast
import Lemma.Bool.EqCast.of.SEq
import Lemma.Vector.SEq.of.All_EqGetS.Eq
import Lemma.Vector.GetUnflatten.eq.Get_AddMul
import Def.Data.Tensor.Tensor
open Tensor List Nat Vector Bool


@[path]
private lemma main
  {X : Tensor α s}
-- given
  (f : α → α)
  (i : Fin X.length) :
-- imply
  (⟨X.data.map f⟩ : Tensor α s).get ⟨i, by simp [LengthTensorMapData.eq.Length X f]⟩ = (⟨(X.get i).data.map f⟩ : Tensor α s.tail) := by
-- proof
  apply Eq.of.EqDataS
  simp [Tensor.get]
  simp [Tensor.toVector]
  have h_take_1 := ProdTake_1.eq.HeadD_1 s
  have h_length := ProdTake_1.eq.Length.of.GtLength_0 (Gt_0 i)
  rw [GetCast_Map.eq.UFnGet.of.Eq.Lt (by simp [h_length]) h_take_1]
  simp only [GetElem.getElem]
  rw [GetSplitAt_1.eq.GetUnflattenCast.fin]
  apply EqCast.of.SEq
  apply SEq.of.All_EqGetS.Eq (by simp)
  intro j
  simp only [GetElem.getElem]
  simp [GetUnflatten.eq.Get_AddMul.fin]
  have h_s := Prod.eq.MulProdS s 1
  rw [GetCast_Map.eq.UFnGet.of.Eq.Lt.fin _ h_s]
  apply congrArg
  rw [GetCast_Map.eq.UFnGet.of.Eq.Lt.fin (by simp [h_length]) h_take_1]
  simp
  rw [GetSplitAt_1.eq.GetUnflattenCast.fin]
  rw [GetCast.eq.Get.of.Eq.fin (by simp)]
  simp [GetUnflatten.eq.Get_AddMul.fin]
  rw [GetCast.eq.Get.of.Eq.fin h_s]

@[path]
private lemma ndarray
  {X : NDArray α s}
-- given
  (f : α → α)
  (i : Fin X.length) :
-- imply
  (X.map f).get (Fin.cast (LengthTensorMapData.eq.Length.ndarray X f).symm i) =
    (X.get i).map f := by
-- proof
  cases s with
  | nil => exact Fin.elim0 i
  | cons n tail =>
    apply congrArg NDArray.mk
    funext j
    rfl


-- created on 2025-10-08
-- updated on 2026-12-13
