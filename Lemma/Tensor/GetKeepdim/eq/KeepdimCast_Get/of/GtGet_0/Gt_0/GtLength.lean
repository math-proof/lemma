import Lemma.Tensor.LengthKeepdim.eq.Length.of.Gt_0
import Lemma.List.GetTail.eq.Get_Add_1.of.GtLengthTail
import Lemma.Tensor.Keepdim.as.RepeatUnsqueeze
import Lemma.Tensor.All_SEqGetS.of.SEq
import Lemma.Tensor.RepeatCast.as.Repeat.of.Eq
import Lemma.List.EraseIdxTail.eq.TailEraseIdx.of.Gt_0.Lt_SubLength
import Lemma.List.TailInsertIdx.eq.InsertIdxTail.of.Gt_0.GtLength_0
import Lemma.Tensor.GetRepeat.as.RepeatGet.of.GtGet_0.GtVal_0
import Lemma.List.GetInsertIdx.eq.Get.of.Gt.GeLength
import Lemma.Tensor.GetUnsqueeze.as.UnsqueezeGet.of.GtGet_0.Gt_0.GtLength_0
import Lemma.Vector.Eq.SEq.SEq
import Lemma.List.EqSetInsertIdxEraseIdx.of.Eq_Get.GtLength
import Lemma.List.TailSet.eq.SetTail.of.Gt_0
import Lemma.Tensor.UnsqueezeCast.as.Unsqueeze.of.Eq
import Lemma.Tensor.SEqRepeatS.of.SEq.Val.Eq
open Tensor List Nat Bool Vector


@[path]
private lemma main
  {d i : ℕ}
  {s : List ℕ}
-- given
  (h_s : s.length > d)
  (h_d : d ≥ 1)
  (h_i : i < s[0])
  (X : Tensor α (s.eraseIdx d)) :
-- imply
  X.keepdim.get ⟨i, by rwa [LengthKeepdim.eq.Length.of.Gt_0 h_d X, Length.eq.Get_0.of.GtLength_0 (by grind), GetEraseIdx.eq.Get.of.Gt.GtLength h_s h_d]⟩ = (cast
    (congrArg (Tensor α) (TailEraseIdx.eq.EraseIdxTail.of.Gt_0.Lt_SubLength h_s h_d))
    (X.get ⟨i, by rw [Length.eq.Get_0.of.GtLength_0 (by grind)]; rwa [GetEraseIdx.eq.Get.of.Gt.GtLength h_s h_d]⟩)).keepdim := by
-- proof
  have h_d0 : d > 0 := by omega
  have h_get_eraseIdx := GetEraseIdx.eq.Get.of.Gt.GtLength h_s h_d0
  have h := Keepdim.as.RepeatUnsqueeze X (d := ⟨d, h_s⟩)
  have h := All_SEqGetS.of.SEq h ⟨i, by rwa [Length.eq.Get_0.of.GtLength h_s]⟩
  have h_dim_add_sub := EqAddSub.of.Ge (by omega : d ≥ 1)
  have h_i : i < ((s.eraseIdx d).insertIdx d 1)[0]'(by grind) := by
    rw [GetInsertIdx.eq.Get.of.Gt.GeLength _ h_d0]
    ·
      rwa [h_get_eraseIdx]
    ·
      rw [LengthEraseIdx.eq.SubLength_1.of.GtLength h_s]
      omega
  rw [GetRepeat.eq.Cast_RepeatGet.of.GtGet_0.GtVal_0.fin h_d0 h_i] at h
  have h_i : i < (s.eraseIdx d)[0]'(by grind) := by
    rwa [h_get_eraseIdx]
  simp [GetUnsqueeze.eq.Cast_UnsqueezeGet.of.GtGet_0.Gt_0.GtLength_0.fin _ h_d0 h_i] at h
  have h_length_pos : (s.eraseIdx d).length > 0 := by
    rw [LengthEraseIdx.eq.SubLength_1.of.GtLength h_s]
    omega
  have h_tail := InsertIdxTail.eq.TailInsertIdx.of.Gt_0.GtLength_0 h_length_pos h_d0 1
  have h_i : i < X.length := by
    rw [Length.eq.Get_0.of.GtLength h_length_pos]
    rwa [GetEraseIdx.eq.Get.of.Gt.GtLength h_s h_d0]
  have h_lt_length_tail : d - 1 < s.tail.length := by
    simp
    omega
  have h_lt_length : d - 1 < ((s.eraseIdx d).tail.insertIdx (d - 1) 1).length := by
    rw [TailEraseIdx.eq.EraseIdxTail.of.Gt_0.Lt_SubLength h_s h_d0]
    apply GtLengthInsertIdxEraseIdx.of.GtLength h_lt_length_tail
  rw [RepeatCast.eq.Cast_Repeat.of.Eq h_tail ((X.get ⟨i, h_i⟩).unsqueeze (d - 1)) s[d] ⟨d - 1, h_lt_length⟩] at h
  apply Eq.SEq.SEq h
  apply SEqCast.of.SEq.Eq
  ·
    rw [EqSetInsertIdxEraseIdx.of.Eq_Get.GtLength (by simpa) (by simp)]
    simp [EqAddSub.of.Ge (by omega : d ≥ 1)]
    rw [EqSetInsertIdxEraseIdx.of.GtLength]
  ·
    have h_eq := TailEraseIdx.eq.EraseIdxTail.of.Gt_0.Lt_SubLength h_s h_d0
    have h := Keepdim.as.RepeatUnsqueeze (cast (congrArg (Tensor α) h_eq) (X.get ⟨i, h_i⟩)) (d := ⟨d - 1, h_lt_length_tail⟩)
    simp at h
    apply SEq.SEq.SEq _ h
    rw [GetTail.eq.Get_Add_1.of.GtLengthTail h_lt_length_tail]
    rw [UnsqueezeCast.eq.Cast_Unsqueeze.of.Eq h_eq]
    have h_s : (s.eraseIdx d).tail.insertIdx (d - 1) 1 = (s.tail.eraseIdx (d - 1)).insertIdx (d - 1) 1 := by
      simp_all
    have := RepeatCast.as.Repeat.of.Eq h_s ((X.get ⟨i, h_i⟩).unsqueeze (d - 1)) s[d - 1 + 1] ⟨d - 1, h_lt_length⟩
    apply SEq.SEq.SEq _ this
    have h_tail_set : ((s.eraseIdx d).tail.insertIdx (d - 1) 1).set (d - 1) s[d] = (((s.eraseIdx d).insertIdx d 1).set d s[d]).tail := by
      rw [TailSet.eq.SetTail.of.Gt_0 h_d0]
      rw [TailInsertIdx.eq.InsertIdxTail.of.Gt_0.GtLength_0 h_length_pos h_d0]
    apply SEqCast.of.SEq.Eq
    .
      simpa [h_dim_add_sub]
    .
      apply SEqRepeatS.of.SEq.Val.Eq _ (by simp) (by rfl)
      simp [EqAddSub.of.Ge (by omega : d ≥ 1)]

@[path]
private lemma ndarray
  {d i : ℕ}
  {s : List ℕ}
-- given
  (h_s : s.length > d)
  (h_d : d ≥ 1)
  (h_i : i < s[0])
  (X : NDArray α (s.eraseIdx d)) :
-- imply
  X.keepdim.get ⟨i, by rwa [LengthKeepdim.eq.Length.of.Gt_0.ndarray h_d X, Length.eq.Get_0.of.GtLength_0.ndarray (by grind), GetEraseIdx.eq.Get.of.Gt.GtLength h_s h_d]⟩ = (cast
    (congrArg (NDArray α) (TailEraseIdx.eq.EraseIdxTail.of.Gt_0.Lt_SubLength h_s h_d))
    (X.get ⟨i, by rw [Length.eq.Get_0.of.GtLength_0.ndarray (by grind)]; rwa [GetEraseIdx.eq.Get.of.Gt.GtLength h_s h_d]⟩)).keepdim := by
-- proof
  have h_d0 : d > 0 := by omega
  have h_get_eraseIdx := GetEraseIdx.eq.Get.of.Gt.GtLength h_s h_d0
  have h := Keepdim.as.RepeatUnsqueeze.ndarray X (d := ⟨d, h_s⟩)
  have h := All_SEqGetS.of.SEq.ndarray h ⟨i, by rwa [Length.eq.Get_0.of.GtLength_0.ndarray (by omega)]⟩
  have h_dim_add_sub := EqAddSub.of.Ge (by omega : d ≥ 1)
  have h_i : i < ((s.eraseIdx d).insertIdx d 1)[0]'(by grind) := by
    rw [GetInsertIdx.eq.Get.of.Gt.GeLength _ h_d0]
    ·
      rwa [h_get_eraseIdx]
    ·
      rw [LengthEraseIdx.eq.SubLength_1.of.GtLength h_s]
      omega
  have h_rep := GetRepeat.as.RepeatGet.of.GtGet_0.GtVal_0.ndarray
    (X := X.unsqueeze ((⟨d, h_s⟩ : Fin s.length) : ℕ))
    (d := ⟨((⟨d, h_s⟩ : Fin s.length) : ℕ), GtLengthInsertIdxEraseIdx.of.GtLength h_s 1⟩) h_d0 h_i s[(⟨d, h_s⟩ : Fin s.length)]
  simp only [GetElem.getElem] at h h_rep
  rw [SEq.cast.comm h_rep] at h
  have h_i : i < (s.eraseIdx d)[0]'(by grind) := by
    rwa [h_get_eraseIdx]
  have h_unsq := GetUnsqueeze.eq.Cast_UnsqueezeGet.of.GtGet_0.Gt_0.GtLength_0.ndarray
    (s := s.eraseIdx d) (d := d) (i := i) (by grind) h_d0 h_i X
  simp only [GetElem.getElem] at h_unsq
  simp [h_unsq] at h
  have h_length_pos : (s.eraseIdx d).length > 0 := by
    rw [LengthEraseIdx.eq.SubLength_1.of.GtLength h_s]
    omega
  have h_tail := InsertIdxTail.eq.TailInsertIdx.of.Gt_0.GtLength_0 h_length_pos h_d0 1
  have h_i : i < X.length := by
    rw [Length.eq.Get_0.of.GtLength_0.ndarray h_length_pos]
    rwa [GetEraseIdx.eq.Get.of.Gt.GtLength h_s h_d0]
  have h_lt_length_tail : d - 1 < s.tail.length := by
    simp
    omega
  have h_lt_length : d - 1 < ((s.eraseIdx d).tail.insertIdx (d - 1) 1).length := by
    rw [TailEraseIdx.eq.EraseIdxTail.of.Gt_0.Lt_SubLength h_s h_d0]
    apply GtLengthInsertIdxEraseIdx.of.GtLength h_lt_length_tail
  rw [RepeatCast.eq.Cast_Repeat.of.Eq.ndarray h_tail ((X.get ⟨i, h_i⟩).unsqueeze (d - 1)) s[d] ⟨d - 1, h_lt_length⟩] at h
  apply Eq.SEq.SEq h
  apply SEqCast.of.SEq.Eq
  ·
    rw [EqSetInsertIdxEraseIdx.of.Eq_Get.GtLength (by simpa) (by simp)]
    simp [EqAddSub.of.Ge (by omega : d ≥ 1)]
    rw [EqSetInsertIdxEraseIdx.of.GtLength]
  ·
    have h_eq := TailEraseIdx.eq.EraseIdxTail.of.Gt_0.Lt_SubLength h_s h_d0
    have h := Keepdim.as.RepeatUnsqueeze.ndarray (cast (congrArg (NDArray α) h_eq) (X.get ⟨i, h_i⟩)) (d := ⟨d - 1, h_lt_length_tail⟩)
    simp at h
    apply SEq.SEq.SEq _ h
    rw [GetTail.eq.Get_Add_1.of.GtLengthTail h_lt_length_tail]
    rw [UnsqueezeCast.eq.Cast_Unsqueeze.of.Eq.ndarray h_eq]
    have h_s : (s.eraseIdx d).tail.insertIdx (d - 1) 1 = (s.tail.eraseIdx (d - 1)).insertIdx (d - 1) 1 := by
      simp_all
    have := RepeatCast.as.Repeat.of.Eq.ndarray h_s ((X.get ⟨i, h_i⟩).unsqueeze (d - 1)) s[d - 1 + 1] ⟨d - 1, h_lt_length⟩
    apply SEq.SEq.SEq _ this
    have h_tail_set : ((s.eraseIdx d).tail.insertIdx (d - 1) 1).set (d - 1) s[d] = (((s.eraseIdx d).insertIdx d 1).set d s[d]).tail := by
      rw [TailSet.eq.SetTail.of.Gt_0 h_d0]
      rw [TailInsertIdx.eq.InsertIdxTail.of.Gt_0.GtLength_0 h_length_pos h_d0]
    apply SEqCast.of.SEq.Eq
    .
      simpa [h_dim_add_sub]
    .
      apply SEqRepeatS.of.SEq.Val.Eq.ndarray _ (by simp) (by change SEq _ _; exact ⟨rfl, HEq.rfl⟩)
      simp [EqAddSub.of.Ge (by omega : d ≥ 1)]


-- created on 2025-10-09
-- updated on 2026-12-24
