import Lemma.Tensor.Select.as.OfVectorMapToVector.of.GtVal_0
import Lemma.Nat.LtMod.of.Lt_Mul
import Lemma.Tensor.Select_0.as.Get.of.GtGet_0.GtLength_0
import Lemma.Tensor.GetRepeat_0.as.Get_Mod_Get.of.GtMul_Get.GtLength_0
import Lemma.Tensor.ToVectorRepeat.as.Map_FunRepeatGet.of.GtGet_0.GtVal_0
import Lemma.Tensor.ToVector.eq.MapRange_Get.of.GtLength_0
import Lemma.Tensor.SEq.of.All_SEqGetS.Eq.Eq
import Lemma.List.EraseIdxSet.eq.EraseIdx
import Lemma.Tensor.GetOfVector.eq.Get
import Lemma.Tensor.SelectCast.as.Select.of.Eq
import Lemma.List.EqCons_Tail.of.Eq_Get_0.GtLength_0
open Tensor List Vector Bool Nat


@[path]
private lemma main
-- given
  (h_d : s.length > d)
  (h_i : i < n * s[d])
  (X : Tensor α s) :
-- imply
  (X.repeat ⟨d, h_d⟩ n).select ⟨d, by simp_all⟩ ⟨i, by aesop⟩ ≃ X.select ⟨d, h_d⟩ ⟨i % s[d], LtMod.of.Lt_Mul h_i⟩ := by
-- proof
  have h_s := Gt_0.of.Gt h_d
  induction d generalizing X s with
  | zero =>
    apply SEq.SEq.SEq (Select_0.as.Get.of.GtGet_0.GtLength_0 (by simpa) (by simpa) (X.repeat ⟨0, h_s⟩ n))
    apply SEq.SEq.SEq (Select_0.as.Get.of.GtGet_0.GtLength_0 (by simpa) (by simp [LtMod.of.Lt_Mul h_i]) X (i := i % s[0]))
    apply GetRepeat_0.as.Get_Mod_Get.of.GtMul_Get.GtLength_0.fin
    assumption
  | succ d ih =>
    rw [Select.eq.Cast_OfVectorMapToVector.of.GtVal_0 (by grind)]
    conv_rhs => rw [Select.eq.Cast_OfVectorMapToVector.of.GtVal_0 (by grind)]
    simp
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
    ·
      rw [HeadD.eq.Get_0.of.GtLength_0 (by simpa)]
      rw [GetSet.eq.Get_0.of.Gt_0.GtLength_0 (by simpa) (by simp)]
      rw [EraseIdxTail.eq.TailEraseIdx.of.Lt_SubLength_1 (by grind)]
      apply EqCons_Tail.of.Eq_Get_0.GtLength_0
      rw [GetEraseIdx.eq.Get.of.Gt.GtLength (by simpa) (by simp)]
      simp
    ·
      rw [EraseIdxTail.eq.TailEraseIdx.of.Lt_SubLength_1 (by grind)]
      rw [HeadD.eq.Get_0.of.GtLength_0 (by simpa)]
      apply EqCons_Tail.of.Eq_Get_0.GtLength_0
      rw [GetEraseIdx.eq.Get.of.Gt.GtLength (by simpa) (by simp)]
    .
      rw [ToVectorRepeat.as.Map_FunRepeatGet.of.GtGet_0.GtVal_0 (by simp)]
      simp
      have h_d := Lt_Sub.of.LtAdd h_d
      have ih := ih (s := s.tail) (by simp [h_d]) (by rwa [GetTail.eq.Get_Add_1.of.Lt_SubLength_1 (by omega)])
      simp only [show s.tail.length > 0 by grind] at ih
      simp at ih
      ·
        rw [ToVector.eq.MapRange_Get.of.GtLength_0 (by simpa)]
        simp
        apply SEq.of.All_SEqGetS.Eq.Eq
        ·
          rw [TailSet.eq.SetTail.of.Gt_0 (by simp)]
          rw [EqSubAdd]
          rw [EraseIdxSet.eq.EraseIdx]
        ·
          intro t
          repeat rw [GetOfVector.eq.Get]
          simp
          have h_t := t.isLt
          have h_fin := EqGetRange.fin (⟨t, by simp_all⟩ : Fin ((s.set (d + 1) (n * s.get ⟨d + 1, by simpa⟩)).headD 1))
          simp only [HeadD.eq.Get_0.of.GtLength_0 (show (s.set (d + 1) (n * s[d + 1])).length > 0 by rwa [LengthSet.eq.Length])] at h_t
          rw [GetSet.eq.Get_0.of.Gt_0.GtLength_0 (by simpa) (by simp)] at h_t
          have h_fin' := EqGetRange.fin (⟨t, by simp only [HeadD.eq.Get_0.of.GtLength_0 h_s]; assumption⟩ : Fin (s.headD 1))
          rw [← Length.eq.Get_0.of.GtLength_0 h_s X] at h_t
          have ih := ih X[t]
          simp only [GetElem.getElem] at ih ⊢
          simp only [h_fin', h_fin]
          apply SEq.symm ∘ SEq.SEq.SEq ih.symm
          rw [SelectCast.eq.Cast_Select.of.Eq (d := ⟨d, by simpa⟩) (by simp) ((X.get ⟨t, by assumption⟩).repeat ⟨d, by simpa⟩ n) ⟨i, by simpa⟩]
          apply SEqCast.of.Eq
          simp
        ·
          repeat rw [HeadD.eq.Get_0.of.GtLength_0 (by simpa)]
          rw [GetSet.eq.Get_0.of.Gt_0.GtLength_0 (by simpa) (by simp)]

@[path]
private lemma ndarray
-- given
  (h_d : s.length > d)
  (h_i : i < n * s[d])
  (X : NDArray α s) :
-- imply
  (X.repeat ⟨d, h_d⟩ n).select ⟨d, by simp_all⟩ ⟨i, by aesop⟩ ≃ X.select ⟨d, h_d⟩ ⟨i % s[d], LtMod.of.Lt_Mul h_i⟩ := by
-- proof
  have h_s := Gt_0.of.Gt h_d
  induction d generalizing X s with
  | zero =>
    apply SEq.SEq.SEq (Select_0.as.Get.of.GtGet_0.GtLength_0.ndarray (by simpa) (by simpa) (X.repeat ⟨0, h_s⟩ n))
    apply SEq.SEq.SEq (Select_0.as.Get.of.GtGet_0.GtLength_0.ndarray (by simpa) (by simp [LtMod.of.Lt_Mul h_i]) X (i := i % s[0]))
    apply GetRepeat_0.as.Get_Mod_Get.of.GtMul_Get.GtLength_0.ndarray
    assumption
  | succ d ih =>
    rw [Select.eq.Cast_OfVectorMapToVector.of.GtVal_0.ndarray (by grind)]
    conv_rhs => rw [Select.eq.Cast_OfVectorMapToVector.of.GtVal_0.ndarray (by grind)]
    simp
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
    ·
      rw [HeadD.eq.Get_0.of.GtLength_0 (by simpa)]
      rw [GetSet.eq.Get_0.of.Gt_0.GtLength_0 (by simpa) (by simp)]
      rw [EraseIdxTail.eq.TailEraseIdx.of.Lt_SubLength_1 (by grind)]
      apply EqCons_Tail.of.Eq_Get_0.GtLength_0
      rw [GetEraseIdx.eq.Get.of.Gt.GtLength (by simpa) (by simp)]
      simp
    ·
      rw [EraseIdxTail.eq.TailEraseIdx.of.Lt_SubLength_1 (by grind)]
      rw [HeadD.eq.Get_0.of.GtLength_0 (by simpa)]
      apply EqCons_Tail.of.Eq_Get_0.GtLength_0
      rw [GetEraseIdx.eq.Get.of.Gt.GtLength (by simpa) (by simp)]
    .
      rw [ToVectorRepeat.as.Map_FunRepeatGet.of.GtGet_0.GtVal_0.ndarray (by simp)]
      simp
      have h_d := Lt_Sub.of.LtAdd h_d
      have ih := ih (s := s.tail) (by simp [h_d]) (by rwa [GetTail.eq.Get_Add_1.of.Lt_SubLength_1 (by omega)])
      simp only [show s.tail.length > 0 by grind] at ih
      simp at ih
      ·
        rw [ToVector.eq.MapRange_Get.of.GtLength_0.ndarray (by simpa)]
        apply SEq.of.All_SEqGetS.Eq.Eq.ndarray
        ·
          rw [TailSet.eq.SetTail.of.Gt_0 (by simp)]
          rw [EqSubAdd]
          rw [EraseIdxSet.eq.EraseIdx]
        ·
          intro t
          simp only [GetOfVector.eq.Get.ndarray]
          dsimp only [List.tail]
          simp only [GetElem.getElem]
          simp only [Function.map, Function.range]
          have h_t := t.isLt
          simp only [HeadD.eq.Get_0.of.GtLength_0 (show (s.set (d + 1) (n * s[d + 1])).length > 0 by rwa [LengthSet.eq.Length])] at h_t
          rw [GetSet.eq.Get_0.of.Gt_0.GtLength_0 (by simpa) (by simp)] at h_t
          rw [← Length.eq.Get_0.of.GtLength_0.ndarray h_s X] at h_t
          have ih := ih X[t]
          simp only [GetElem.getElem] at ih
          apply SEq.symm ∘ SEq.SEq.SEq ih.symm
          have h_d_tail : d < s.tail.length := by simp; omega
          have h_s0 : (s.tail.set d (n * s.tail[d]'h_d_tail)) = (s.set (d + 1) (n * s[d + 1])).tail := by
            rw [TailSet.eq.SetTail.of.Gt_0 (show d + 1 > 0 by omega)]
            simp only [EqSubAdd]
            rw [GetTail.eq.Get_Add_1.of.Lt_SubLength_1 (by omega)]
          exact SEq.trans
            (SEq.of.Eq (SelectCast.eq.Cast_Select.of.Eq.ndarray (s' := (s.set (d + 1) (n * s[d + 1])).tail) (d := ⟨d, by simp; omega⟩) (h_s := h_s0) ((X.get ⟨t, by assumption⟩).repeat ⟨d, by simp; omega⟩ n) ⟨i, by simp; omega⟩))
            (SEqCast.of.Eq (congrArg (fun k => k.eraseIdx d) h_s0) _)
        ·
          repeat rw [HeadD.eq.Get_0.of.GtLength_0 (by simpa)]
          rw [GetSet.eq.Get_0.of.Gt_0.GtLength_0 (by simpa) (by simp)]


-- created on 2025-10-05
-- updated on 2026-12-21
