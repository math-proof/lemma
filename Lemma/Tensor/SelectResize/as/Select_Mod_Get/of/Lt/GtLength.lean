import Lemma.List.EqCons_Tail.of.Eq_Get_0.GtLength_0
import Lemma.List.EraseIdxSet.eq.EraseIdx
import Lemma.List.HeadDSet.eq.Get_0.of.Gt_0.LtLength
import Lemma.Tensor.GetResize_0.as.Get.of.GtLength_0
import Lemma.Tensor.SEqResizeS.of.SEq.Val.Eq
import Lemma.Tensor.SEqSelectS.of.SEq
import Lemma.Tensor.Select.as.OfVectorMapToVector.of.GtVal_0
import Lemma.Tensor.SelectCast.as.Select.of.Eq
import Lemma.Tensor.Select_0.as.Get.of.GtGet_0.GtLength_0
import Lemma.Tensor.ToVector.eq.MapRange_Get.of.GtLength_0
import Lemma.Tensor.ToVectorResize.eq.Map_FunResizeGet.of.GtVal_0
open Bool List Nat Tensor Vector


@[path]
private lemma main
  [Zero α]
  {d i n : ℕ}
-- given
  (h_d : s.length > d)
  (h_i : i < s[d])
  (X : Tensor α s) :
-- imply
  (X.resize ⟨d, h_d⟩ (s[d] ⊔ n)).select ⟨d, by simp_all⟩ ⟨i, by aesop⟩ ≃ X.select ⟨d, h_d⟩ ⟨i, by grind⟩ := by
-- proof
  have h_s := Gt_0.of.Gt h_d
  induction d generalizing X s with
  | zero =>
    apply SEq.SEq.SEq (Select_0.as.Get.of.GtGet_0.GtLength_0 (by simpa) (by grind) (X.resize ⟨0, h_s⟩ (s[0] ⊔ n)) (i := i))
    apply SEq.SEq.SEq (Select_0.as.Get.of.GtGet_0.GtLength_0 (by simpa) h_i X (i := i))
    simp only [GetElem.getElem]
    apply GetResize_0.as.Get.of.GtLength_0.fin (i := ⟨i, by grind⟩)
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
    ·
      rw [ToVectorResize.eq.Map_FunResizeGet.of.GtVal_0 (by simp)]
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
          simp only [HeadDSet.eq.Get_0.of.Gt_0.LtLength (s := s) (d := d + 1) (by grind) (by grind)] at h_t
          have h_fin := EqGetRange.fin (⟨t, by simpa only [HeadDSet.eq.Get_0.of.Gt_0.LtLength (s := s) (d := d + 1) (by grind) (by grind)]⟩ : Fin ((s.set (d + 1) (s.get ⟨d + 1, by grind⟩ ⊔ n)).headD 1))
          have h_fin' := EqGetRange.fin (⟨t, by simp only [HeadD.eq.Get_0.of.GtLength_0 h_s]; assumption⟩ : Fin (s.headD 1))
          rw [← Length.eq.Get_0.of.GtLength_0 h_s X] at h_t
          have ih := ih X[t]
          simp only [GetElem.getElem] at ih ⊢
          simp only [h_fin', h_fin]
          apply SEq.symm ∘ SEq.SEq.SEq ih.symm
          erw [SelectCast.eq.Cast_Select.of.Eq (d := ⟨d, by simpa⟩) (by simp) ((X.get ⟨t, by assumption⟩).resize ⟨d, by simpa⟩ ((s.get ⟨d + 1, by grind⟩ ⊔ n))) ⟨i, by simp; grind⟩]
          apply SEqCast.of.SEq.Eq (by simp)
          simp
          apply SEqSelectS.of.SEq
          apply SEqResizeS.of.SEq.Val.Eq (by simp) (by simp)
          rfl
        ·
          repeat rw [HeadD.eq.Get_0.of.GtLength_0 (by simpa)]
          rw [GetSet.eq.Get_0.of.Gt_0.GtLength_0 (by simpa) (by simp)]

@[path]
private lemma ndarray
  [Zero α]
  {d i n : ℕ}
-- given
  (h_d : s.length > d)
  (h_i : i < s[d])
  (X : NDArray α s) :
-- imply
  (X.resize ⟨d, h_d⟩ (s[d] ⊔ n)).select ⟨d, by simp_all⟩ ⟨i, by aesop⟩ ≃ X.select ⟨d, h_d⟩ ⟨i, by grind⟩ := by
-- proof
  have h_s := Gt_0.of.Gt h_d
  induction d generalizing X s with
  | zero =>
    apply SEq.SEq.SEq (Select_0.as.Get.of.GtGet_0.GtLength_0.ndarray (by simpa) (by grind) (X.resize ⟨0, h_s⟩ (s[0] ⊔ n)) (i := i))
    apply SEq.SEq.SEq (Select_0.as.Get.of.GtGet_0.GtLength_0.ndarray (by simpa) h_i X (i := i))
    simp only [GetElem.getElem]
    apply GetResize_0.as.Get.of.GtLength_0.ndarray (i := ⟨i, by grind⟩)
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
    ·
      rw [ToVectorResize.eq.Map_FunResizeGet.of.GtVal_0.ndarray (by simp)]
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
          simp only [HeadD.eq.Get_0.of.GtLength_0 (show (s.set (d + 1) (s[d + 1] ⊔ n)).length > 0 by rwa [LengthSet.eq.Length])] at h_t
          rw [GetSet.eq.Get_0.of.Gt_0.GtLength_0 (by simpa) (by simp)] at h_t
          rw [← Length.eq.Get_0.of.GtLength_0.ndarray h_s X] at h_t
          have ih := ih X[t]
          simp only [GetElem.getElem] at ih
          apply SEq.symm ∘ SEq.SEq.SEq ih.symm
          apply SEqSelectS.of.SEq.ndarray
          apply SEqCast.of.SEq.Eq
            (TailSet.eq.SetTail.of.Gt_0 (show d + 1 > 0 by omega) s (s[d + 1] ⊔ n)).symm
          simp
          apply SEqResizeS.of.SEq.Val.Eq.ndarray (by simp) (by simp)
          change SEq _ _
          rfl
        ·
          repeat rw [HeadD.eq.Get_0.of.GtLength_0 (by simpa)]
          rw [GetSet.eq.Get_0.of.Gt_0.GtLength_0 (by simpa) (by simp)]


-- created on 2026-07-30
-- updated on 2026-12-25
