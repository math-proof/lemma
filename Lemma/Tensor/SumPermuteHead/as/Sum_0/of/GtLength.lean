import Lemma.Tensor.GetSum_0.as.SumSelect.of.GtGet_0.GtLength_0
import Lemma.Tensor.GetPermuteHead.as.PermuteHeadSelect.of.GtGet_1.GtLength_1
import Lemma.Tensor.GetSum.as.SumGet.of.GtGet_0.Gt_0.GtLength
import Lemma.Tensor.SEqPermuteHead_1
import Lemma.Tensor.SEqSumS.of.SEq
import Def.Data.Tensor.Defs.Part3
import Def.ListNat.ListNat.ListNat
import Def.Data.Vector.Basic.Part2
import Init.Data.List.Nat.Prod
import Def.Tensor.Tensor_EraseIdx.Nat
open Bool List Nat Tensor


@[path]
private lemma main
  [AddCommMonoid α]
  {d : ℕ}
-- given
  (h : s.length > d)
  (X : Tensor α s) :
-- imply
  (X.permuteHead (d + 1)).sum d ≃ X.sum 0 := by
-- proof
  induction d generalizing X s with
  | zero =>
    simp
    apply SEqSumS.of.SEq
    apply SEqPermuteHead_1
  | succ d ih =>
    match s with
    | [] =>
      simp at h
    | s₀ :: s =>
      simp at h
      have h_s : s.length > 0 := by omega
      have h_d : d + 1 ≤ s.length := by omega
      have h_d1 : (d + 1) ≥ (s.take (d + 1)).length := by simp
      apply SEq.of.All_SEqGetS.Eq.GtLength_0
      ·
        intro t
        have h_t := t.isLt
        simp [EraseIdxAppend.eq.Append_EraseIdx.of.LeLength h_d1] at h_t
        rw [GetAppend.eq.Get.of.GtLength (by simpa)] at h_t
        rw [GetTake.eq.Get.of.GtLengthTake (by simpa)] at h_t
        rw [GetSum.eq.Cast_SumGet.of.GtGet_0.Gt_0.GtLength.fin]
        ·
          simp
          apply SEqCast.of.SEq.Eq
          ·
            simp
            rw [EraseIdxTail.eq.TailEraseIdx.of.Lt_SubLength_1]
            simp
            rw [EqMin.of.Le h_d]
            rwa [EqAdd_Sub.of.Ge h_d]
          ·
            have := GetPermuteHead.as.PermuteHeadSelect.of.GtGet_1.GtLength_1 (by simpa) (by simpa) X (d := d + 1) (k := t)
            have := SEqSumS.of.SEq this d
            apply this.trans
            have h_length : ((s₀ :: s).eraseIdx 1).length > d := by
              simp
              omega
            have ih := ih h_length (X.select ⟨1, by simpa⟩ ⟨t, by simpa⟩)
            apply ih.trans
            .
              apply SumSelect.as.GetSum_0.of.GtGet_0.GtLength_0 _ h_t
              simp
              rw [LengthEraseIdx.eq.SubLength_1.of.GtLength (by simp; omega)]
              simp
              left
              exact h_s
            .
              simp
              rw [EraseIdxAppend.eq.Append_EraseIdx.of.LeLength (by omega)]
              simp [EqMin.of.Le h_d]
        ·
          simp [EqMin.of.Le h_d]
        ·
          simp
        ·
          simp
          rw [GetAppend.eq.Get.of.GtLength (by simpa)]
          rwa [GetTake.eq.Get.of.GtLengthTake (by simpa)]

@[path]
private lemma ndarray
  [AddCommMonoid α]
  {d : ℕ}
-- given
  (h : s.length > d)
  (X : NDArray α s) :
-- imply
  (X.permuteHead (d + 1)).sum d ≃ X.sum 0 := by
-- proof
  induction d generalizing X s with
  | zero =>
    simp
    apply SEqSumS.of.SEq.ndarray
    apply SEqPermuteHead_1.ndarray
  | succ d ih =>
    match s with
    | [] =>
      simp at h
    | s₀ :: s =>
      simp at h
      have h_s : s.length > 0 := by omega
      have h_d : d + 1 ≤ s.length := by omega
      have h_d1 : (d + 1) ≥ (s.take (d + 1)).length := by simp
      apply SEq.of.All_SEqGetS.Eq.GtLength_0.ndarray
      ·
        intro t
        have h_t := t.isLt
        simp [EraseIdxAppend.eq.Append_EraseIdx.of.LeLength h_d1] at h_t
        rw [GetAppend.eq.Get.of.GtLength (by simpa)] at h_t
        rw [GetTake.eq.Get.of.GtLengthTake (by simpa)] at h_t
        have h_shape :
          (((s₀ :: s).take (d + 1 + 1)).rotate 1 ++ (s₀ :: s).drop (d + 1 + 1)).eraseIdx (d + 1) =
            (s₀ :: s).eraseIdx 0 := by
          simp [EraseIdxAppend.eq.Append_EraseIdx.of.LeLength h_d1]
          have hmin : (d + 1) ⊓ s.length = d + 1 := Nat.min_eq_left h_d
          rw [hmin]
          simp
        have h_getL : ↑t < ((X.permuteHead (d + 1 + 1)).sum (d + 1)).length := by
          have h_pos : 0 < ((((s₀ :: s).take (d + 1 + 1)).rotate 1 ++ (s₀ :: s).drop (d + 1 + 1)).eraseIdx (d + 1)).length := by
            rw [h_shape]
            simpa using h_s
          have := Length.eq.Get_0.of.GtLength_0.ndarray h_pos ((X.permuteHead (d + 1 + 1)).sum (d + 1))
          rw [this]
          simpa using t.isLt
        have h_getR : ↑t < (X.sum 0).length := by
          have := LengthSum.eq.Get_0.of.GtLength_0.ndarray h_s X
          rwa [this]
        have h_i :
          ↑t < (((s₀ :: s).take (d + 1 + 1)).rotate 1 ++ (s₀ :: s).drop (d + 1 + 1))[0] := by
          have h_pos : 0 < ((((s₀ :: s).take (d + 1 + 1)).rotate 1 ++ (s₀ :: s).drop (d + 1 + 1)).eraseIdx (d + 1)).length := by
            rw [h_shape]
            simpa using h_s
          have h_head :
            ((((s₀ :: s).take (d + 1 + 1)).rotate 1 ++ (s₀ :: s).drop (d + 1 + 1)).eraseIdx (d + 1))[0] =
              (((s₀ :: s).take (d + 1 + 1)).rotate 1 ++ (s₀ :: s).drop (d + 1 + 1))[0] := by
            rw [List.getElem_eraseIdx]
            simp
          rw [← h_head]
          simpa using t.isLt
        have hGet := GetSum.eq.Cast_SumGet.of.GtGet_0.Gt_0.GtLength.ndarray
          (d := d + 1) (i := (↑t : ℕ))
          (by simp; omega) (by omega) h_i
          (X.permuteHead (d + 1 + 1))
        change ((X.permuteHead (d + 1 + 1)).sum (d + 1))[↑t]'h_getL ≃ (X.sum 0)[↑t]'h_getR
        erw [hGet]
        ·
          simp
          apply SEqCast.of.SEq.Eq
          ·
            simp
            rw [EraseIdxTail.eq.TailEraseIdx.of.Lt_SubLength_1]
            simp
            rw [EqMin.of.Le h_d]
            rwa [EqAdd_Sub.of.Ge h_d]
          ·
            have := GetPermuteHead.as.PermuteHeadSelect.of.GtGet_1.GtLength_1.ndarray (by simpa) (by simpa) X (d := d + 1) (k := t)
            have := SEqSumS.of.SEq.ndarray this d
            apply this.trans
            apply (ih (by simp; omega) (X.select ⟨1, by simpa⟩ ⟨t, by simpa⟩)).trans
            .
              apply SumSelect.as.GetSum_0.of.GtGet_0.GtLength_0.ndarray _ h_t
              simp
              rw [LengthEraseIdx.eq.SubLength_1.of.GtLength (by simp; omega)]
              simp
              omega
      ·
        simp [EraseIdxAppend.eq.Append_EraseIdx.of.LeLength h_d1]
        have hmin : (d + 1) ⊓ s.length = d + 1 := Nat.min_eq_left h_d
        rw [hmin]
        simp


-- created on 2025-10-31
-- updated on 2026-12-30
