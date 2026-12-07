import Lemma.Tensor.Select.eq.OfVectorMapToVector.of.GtLength
import Lemma.Vector.Get.of.Eq.Lt
import Lemma.Tensor.DataGet.as.GetSplitAtData.of.GtLength_0
import Lemma.Tensor.DataCast.as.Data.of.Eq
import Lemma.Tensor.Select_0.as.Get.of.GtGet_0.GtLength_0
import Lemma.List.ProdTake_1.eq.HeadD_1
import Lemma.Tensor.LengthGet.eq.Get_0.of.GtGet_0.GtLength_1
import Lemma.Tensor.LengthSelect.eq.Get_0.of.GtGet.GtLength.Gt_0
import Lemma.Vector.MapMap.eq.Map_Comp
open List Tensor Vector Bool


@[path, cast]
private lemma main
-- given
  (h_s : s.length > 0)
  (h_i : i < s[0])
  (h_j : j < n)
  (X : Tensor α (n :: s)) :
-- imply
  (X.select ⟨1, by grind⟩ ⟨i, by grind⟩).get ⟨j, by
    rw [LengthSelect.eq.Get_0.of.GtGet.GtLength.Gt_0 (by omega) (by simp; omega) (by simpa using h_i)]
    simpa using h_j
  ⟩ ≃ (X.get ⟨j, by simpa [Length.eq.Get_0.of.GtLength_0]⟩).get ⟨i, by rwa [LengthGet.eq.Get_0.of.GtGet_0.GtLength_1 (by grind) (by grind)]⟩ := by
-- proof
  unfold Tensor.get toVector
  simp only [GetElem.getElem]
  repeat rw [GetCast.eq.Get.of.Eq.fin (by apply ProdTake_1.eq.HeadD_1)]
  repeat rw [GetMap.eq.UFnGet.of.Lt.fin]
  apply SEq.of.SEqDataS.Eq <;>
    simp
  apply SEq_Cast.of.SEq.Eq
  ·
    simp
  ·
    simp only [GetElem.getElem]
    erw [GetSplitAt_1.eq.GetUnflatten.of.Lt.fin h_j]
    erw [Select.eq.OfVectorMapToVector.of.GtLength (by grind) (i := ⟨i, by grind⟩)]
    simp [DataOfVector.eq.FlattenMapData]
    erw [MapMap.eq.Map_Comp]
    erw [EqUnflattenFlatten]
    erw [GetMap.eq.UFnGet.fin]
    apply SEqCast.of.SEq.Eq (by simp)
    conv_lhs => simp
    erw [Select_0.eq.Cast_Get.of.GtGet_0.GtLength_0]
    rw [DataCast.eq.Cast_Data.of.Eq (by simp)]
    apply SEqCast.of.SEq.Eq
    ·
      simp
    ·
      erw [DataGet.eq.Cast_GetSplitAtData.of.GtLength_0.fin (by grind) (X.toVector.get ⟨j, by grind⟩) ⟨i, by grind⟩]
      apply SEqCast.of.SEq.Eq
      ·
        simp
      ·
        apply SEq.of.Eq
        apply Get.of.Eq.Lt
        congr
        simp
        erw [GetToVector.eq.Get.fin (i := ⟨j, by simpa [Length.eq.Get_0.of.Ne_Nil]⟩)]
        rw [GetVal.eq.Get.of.Lt (by grind)]
        apply Eq.of.EqDataS
        rw [DataGet.eq.Cast_GetSplitAtData.of.GtLength_0.fin (i := ⟨j, by grind⟩) (by simp)]
        apply EqCast.of.SEq
        apply SEq.of.Eq
        simp [GetElem.getElem]


-- created on 2025-11-01
-- updated on 2026-12-07
