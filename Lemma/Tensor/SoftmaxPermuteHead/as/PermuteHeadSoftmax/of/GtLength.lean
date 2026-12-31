import Lemma.Tensor.SelectSoftmax.eq.SoftmaxSelect.of.Lt
import Lemma.Tensor.SEqPermuteHeadS.of.SEq
import Lemma.Tensor.GetPermuteHead.as.PermuteHeadSelect.of.GtGet_1.GtLength_1
import Lemma.Tensor.GetSoftmax.eq.SoftmaxGet.of.GtGet_0.Gt_0.GtLength
import Lemma.Tensor.SEqPermuteHead_1
import Lemma.Tensor.SEqSoftmaxS.of.SEq
open Bool List Nat Tensor
set_option maxHeartbeats 250000

@[path]
private lemma main
  [Exp α]
  {d : ℕ}
-- given
  (h : s.length > d)
  (X : Tensor α s) :
-- imply
  (X.permuteHead (d + 1)).softmax d ≃ (X.softmax 0).permuteHead (d + 1) := by
-- proof
  induction d generalizing X s with
  | zero =>
    simp
    have := SEqPermuteHead_1 (X.softmax 0)
    symm
    apply this.trans
    apply SEqSoftmaxS.of.SEq
    apply SEq_PermuteHead_1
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
        simp at h_t
        rw [GetAppend.eq.Get.of.GtLength (by simpa)] at h_t
        rw [GetTake.eq.Get.of.GtLengthTake (by simpa)] at h_t
        rw [GetSoftmax.eq.SoftmaxGet.of.GtGet_0.Gt_0.GtLength.fin]
        ·
          simp
          have := GetPermuteHead.as.PermuteHeadSelect.of.GtGet_1.GtLength_1 (by simpa) (by simpa) X (d := d + 1) (k := t)
          have := SEqSoftmaxS.of.SEq this d
          apply this.trans
          have h_length : ((s₀ :: s).eraseIdx 1).length > d := by
            simp
            omega
          have ih := ih h_length (X.select ⟨1, by simpa⟩ ⟨t, by simpa⟩)
          apply ih.trans
          ·
            have := GetPermuteHead.as.PermuteHeadSelect.of.GtGet_1.GtLength_1 (by simpa) (by simpa) (X.softmax 0) (d := d + 1) (k := t)
            symm
            apply this.trans
            apply SEqPermuteHeadS.of.SEq
            apply SEq.of.Eq
            .
              rw [SelectSoftmax.eq.SoftmaxSelect.of.Lt]
              simp
            .
              simp
          ·
            simp
        ·
          simp [EqMin.of.Le h_d]
        ·
          simp
        ·
          simp
          rw [GetAppend.eq.Get.of.GtLength (show 0 < (s.take (d + 1)).length by simpa)]
          rwa [GetTake.eq.Get.of.GtLengthTake (by simpa)]

@[path]
private lemma ndarray
  [Exp α]
  {d : ℕ}
-- given
  (h : s.length > d)
  (X : NDArray α s) :
-- imply
  (X.permuteHead (d + 1)).softmax d ≃ (X.softmax 0).permuteHead (d + 1) := by
-- proof
  induction d generalizing X s with
  | zero =>
    simp
    have := SEqPermuteHead_1.ndarray (X.softmax 0)
    symm
    apply this.trans
    apply SEqSoftmaxS.of.SEq.ndarray
    exact (SEqPermuteHead_1.ndarray X).symm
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
        simp at h_t
        rw [GetAppend.eq.Get.of.GtLength (by simpa)] at h_t
        rw [GetTake.eq.Get.of.GtLengthTake (by simpa)] at h_t
        have h_get := GetSoftmax.eq.SoftmaxGet.of.GtGet_0.LtAdd_1Length.ndarray (i := t) (d := d)
          (by simp [EqMin.of.Le h_d])
          (by simp; rwa [GetAppend.eq.Get.of.GtLength (by simpa), GetTake.eq.Get.of.GtLengthTake (by simpa)])
          (X.permuteHead (d + 1 + 1))
        simp only [GetElem.getElem] at h_get
        rw [h_get]
        ·
          simp
          have := GetPermuteHead.as.PermuteHeadSelect.of.GtGet_1.GtLength_1.ndarray (by simpa) (by simpa) X (d := d + 1) (k := t)
          have := SEqSoftmaxS.of.SEq.ndarray this d
          apply this.trans
          apply (ih (by simp; omega) (X.select ⟨1, by simpa⟩ ⟨t, by simpa⟩)).trans
          ·
            have := GetPermuteHead.as.PermuteHeadSelect.of.GtGet_1.GtLength_1.ndarray (by simpa) (by simpa) (X.softmax 0) (d := d + 1) (k := t)
            symm
            apply this.trans
            apply SEqPermuteHeadS.of.SEq.ndarray
            apply SEq.of.Eq
            .
              rw [SelectSoftmax.eq.SoftmaxSelect.of.Lt.ndarray]
              simp
            .
              simp
          ·
            simp


-- created on 2025-11-17
-- updated on 2027-01-01
