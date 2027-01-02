import Lemma.Bool.Cast.of.SEq.Eq
import Lemma.List.EqGetInsertIdx.GeLength
import Lemma.List.EraseIdxEraseIdx.of.Gt.GtLength
import Lemma.List.GetEraseIdx.eq.Get_Add_1.of.Le.LtAdd_1Length
import Lemma.Tensor.RepeatCast.as.Repeat.of.Eq
import Lemma.Tensor.SEqRepeatS.of.SEq
import Lemma.Tensor.SEqSelectS.of.SEq.Val.Val
import Lemma.Tensor.SelectCast.as.Select.of.Eq
import Lemma.Tensor.SelectRepeat.as.RepeatSelect.of.Lt
import Lemma.Tensor.SelectUnsqueeze.as.UnsqueezeSelect.of.Le
import Lemma.Tensor.UnsqueezeCast.as.Unsqueeze.of.Eq
import Instance.Data.Tensor.Tensor
import Lemma.Nat.NotLt.is.Ge
import Lemma.List.Lt_LengthInsertIdxEraseIdx.GtLength
import Lemma.List.EqEraseIdx.LeLength
import Def.Tensor_EraseIdx.Tensor
open Bool List Nat Tensor


/--
attribute generated:
- [path](?lemma=Tensor.SelectKeepdim.eq.KeepdimCast_Select.of.Lt)
- [comm](?lemma=Tensor.KeepdimCast_Select.eq.SelectKeepdim.of.Lt)
-/
@[path, comm]
private lemma main
  {s : List ℕ}
  {d : Fin s.length}
  {k : ℕ}
-- given
  (h_k : k < d)
  (X : Tensor α (s.eraseIdx k))
  (i : Fin s[d]) :
-- imply
  have h_get := GetEraseIdx.eq.Get_Add_1.of.Le.LtAdd_1Length (s := s) (j := d - 1) (i := k) (by omega) (by omega)
  have h_eraseIdx := (EraseIdxEraseIdx.of.Gt.GtLength (s := s) (i := d) (j := k) (by omega) h_k).symm
  have h_d_length : d - 1 < (s.eraseIdx k).length := by
    rw [LengthEraseIdx.eq.SubLength_1.of.GtLength (by omega)]
    omega
  have h_i_get : ↑i < (s.eraseIdx k)[d.val - 1] := by
    simp [h_get, EqAddSub.of.Ge (Ge_1.of.Gt h_k)]
  X.keepdim.select d i = (cast (congrArg (Tensor α) h_eraseIdx) (X.select ⟨d - 1, h_d_length⟩ ⟨i, h_i_get⟩)).keepdim := by
-- proof
  intro h_get h_eraseIdx h_d_length h_i_get
  unfold Tensor.keepdim
  simp
  split_ifs with h_k_length h_k_length'
  have h_set : (((s.eraseIdx k).insertIdx k 1).set k (s[k] * ((s.eraseIdx k).insertIdx k 1)[k]'(by grind))) = s := by
    simp [EqSetInsertIdxEraseIdx.of.GtLength]
  have h_length := LengthInsertIdxEraseIdx.eq.Length.of.GtLength h_k_length 1
  have h_i_lt : i < ((s.eraseIdx k).insertIdx k 1)[d] := by
    simp [GetInsertIdx.eq.Get.of.Lt.GeLength (by omega) h_k (s := s.eraseIdx k) 1]
    omega
  have := SelectCast.eq.Cast_Select.of.Eq (i := ⟨i, by simp; rwa [GetSet.eq.Get.Lt.GtLength (by omega) (by omega)]⟩) (d := ⟨d, by rw [LengthSet.eq.Length]; omega⟩) h_set (X := ((X.unsqueeze k).repeat ⟨k, by simpa [h_length]⟩ s[k]))
  simp at this
  rw [this]
  apply Cast.of.SEq.Eq
  ·
    simp [EqSetInsertIdxEraseIdx.of.GtLength]
  ·
    rw [GetEraseIdx.eq.Get.of.Gt.GtLength (by omega) (by omega)]
    rw [UnsqueezeCast.eq.Cast_Unsqueeze.of.Eq h_eraseIdx]
    have h_insertIdx : (((s.eraseIdx k).eraseIdx (d - 1)).insertIdx k 1) = (((s.eraseIdx d).eraseIdx k).insertIdx k 1) := by
      rw [h_eraseIdx]
    have k_le : k ≤ ((s.eraseIdx k).eraseIdx (d - 1)).length := by
      rw [LengthEraseIdx.eq.SubLength_1.of.GtLength (by omega)]
      omega
    rw [RepeatCast.eq.Cast_Repeat.of.Eq h_insertIdx ((X.select ⟨d - 1, h_d_length⟩ ⟨i, h_i_get⟩).unsqueeze k) s[k] ⟨k, by rw [LengthInsertIdx.eq.Add1Length.of.GeLength (by omega)]; omega⟩]
    apply SEq_Cast.of.SEq.Eq
    ·
      simp [h_eraseIdx]
    ·
      rw [SelectRepeat.eq.Cast_RepeatSelect.of.Lt (by simpa) (X.unsqueeze k) (d := ⟨d, by grind⟩) ⟨i, by simp; grind⟩]
      apply SEqCast.of.SEq.Eq
      ·
        simp
        rw [EraseIdxSet.eq.SetEraseIdx.Lt (by omega)]
        rw [GetEraseIdx.eq.Get.of.Gt.GtLength (by omega) (by omega)]
        rw [EqGetInsertIdx.GeLength (by omega)]
        simp
      ·
        apply SEqRepeatS.of.SEq
        have := SelectUnsqueeze.as.UnsqueezeSelect.of.Le (by simp; omega) X ⟨i, by omega⟩ (k := k) (d := ⟨d - 1, by omega⟩)
        simp at this
        symm
        apply this.symm.trans
        apply SEqSelectS.of.SEq.Val.Val
        .
          simp
          omega
        .
          rfl
        .
          rfl
  repeat grind

@[path, comm]
private lemma ndarray
  {s : List ℕ}
  {d : Fin s.length}
  {k : ℕ}
-- given
  (h_k : k < d)
  (X : NDArray α (s.eraseIdx k))
  (i : Fin s[d]) :
-- imply
  have h_get := GetEraseIdx.eq.Get_Add_1.of.Le.LtAdd_1Length (s := s) (j := d - 1) (i := k) (by omega) (by omega)
  have h_eraseIdx := (EraseIdxEraseIdx.of.Gt.GtLength (s := s) (i := d) (j := k) (by omega) h_k).symm
  have h_d_length : d - 1 < (s.eraseIdx k).length := by
    rw [LengthEraseIdx.eq.SubLength_1.of.GtLength (by omega)]
    omega
  have h_i_get : ↑i < (s.eraseIdx k)[d.val - 1] := by
    simp [h_get, EqAddSub.of.Ge (Ge_1.of.Gt h_k)]
  X.keepdim.select d i = (cast (congrArg (NDArray α) h_eraseIdx) (X.select ⟨d - 1, h_d_length⟩ ⟨i, h_i_get⟩)).keepdim := by
-- proof
  intro h_get h_eraseIdx h_d_length h_i_get
  unfold NDArray.keepdim
  simp
  split_ifs with h_k_length h_k_length'
  have h_set : (((s.eraseIdx k).insertIdx k 1).set k (s[k] * ((s.eraseIdx k).insertIdx k 1)[k]'(by grind))) = s := by
    simp [EqSetInsertIdxEraseIdx.of.GtLength]
  have h_length := LengthInsertIdxEraseIdx.eq.Length.of.GtLength h_k_length 1
  have h_i_lt : i < ((s.eraseIdx k).insertIdx k 1)[d] := by
    simp [GetInsertIdx.eq.Get.of.Lt.GeLength (by omega) h_k (s := s.eraseIdx k) 1]
    omega
  have := SelectCast.eq.Cast_Select.of.Eq.ndarray (i := ⟨i, by simp; rwa [GetSet.eq.Get.Lt.GtLength (by omega) (by omega)]⟩) (d := ⟨d, by rw [LengthSet.eq.Length]; omega⟩) h_set (X := ((X.unsqueeze k).repeat ⟨k, by simpa [h_length]⟩ s[k]))
  simp at this
  rw [this]
  apply Cast.of.SEq.Eq
  ·
    simp [EqSetInsertIdxEraseIdx.of.GtLength]
  ·
    rw [GetEraseIdx.eq.Get.of.Gt.GtLength (by omega) (by omega)]
    rw [UnsqueezeCast.eq.Cast_Unsqueeze.of.Eq.ndarray h_eraseIdx]
    have h_insertIdx : (((s.eraseIdx k).eraseIdx (d - 1)).insertIdx k 1) = (((s.eraseIdx d).eraseIdx k).insertIdx k 1) := by
      rw [h_eraseIdx]
    have k_le : k ≤ ((s.eraseIdx k).eraseIdx (d - 1)).length := by
      rw [LengthEraseIdx.eq.SubLength_1.of.GtLength (by omega)]
      omega
    rw [RepeatCast.eq.Cast_Repeat.of.Eq.ndarray h_insertIdx ((X.select ⟨d - 1, h_d_length⟩ ⟨i, h_i_get⟩).unsqueeze k) s[k] ⟨k, by rw [LengthInsertIdx.eq.Add1Length.of.GeLength (by omega)]; omega⟩]
    apply SEq_Cast.of.SEq.Eq
    ·
      simp [h_eraseIdx]
    ·
      rw [SelectRepeat.eq.Cast_RepeatSelect.of.Lt.ndarray (by simpa) (X.unsqueeze k) (d := ⟨d, by grind⟩) ⟨i, by simp; grind⟩]
      apply SEqCast.of.SEq.Eq
      ·
        simp
        rw [EraseIdxSet.eq.SetEraseIdx.Lt (by omega)]
        rw [GetEraseIdx.eq.Get.of.Gt.GtLength (by omega) (by omega)]
        rw [EqGetInsertIdx.GeLength (by omega)]
        simp
      ·
        apply SEqRepeatS.of.SEq.ndarray
        have := SelectUnsqueeze.as.UnsqueezeSelect.of.Le.ndarray (by simp; omega) X ⟨i, by omega⟩ (k := k) (d := ⟨d - 1, by omega⟩)
        simp at this
        change SEq _ _ at this ⊢
        symm
        apply this.symm.trans
        apply SEqSelectS.of.SEq.Val.Val.ndarray
        .
          simp
          omega
        .
          rfl
        .
          change SEq _ _
          rfl
  repeat grind


-- created on 2025-11-17
-- updated on 2026-12-20
