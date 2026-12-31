import Lemma.List.Permute.eq.AppendRotateTake___Drop.of.GtLength_0
import Lemma.Nat.EqAdd0
import Lemma.Tensor.GetPermute.as.PermuteGet.of.GtGet_0.LtAdd_1Length
import Lemma.Tensor.SoftmaxCast.as.Softmax.of.Eq
import Lemma.Tensor.SoftmaxPermuteHead.as.PermuteHeadSoftmax.of.GtLength
open Bool List Nat Tensor

/--
similar with Tensor.SumPermute.as.PermuteSum.of.GtLength_Add
-/
@[path]
private lemma main
  [Exp α]
  {i d : ℕ}
-- given
  (h : s.length > i + d)
  (X : Tensor α s) :
-- imply
  (X.permute ⟨i, by grind⟩ d).softmax (i + d) ≃ (X.softmax i).permute ⟨i, by grind⟩ d := by
-- proof
  induction i generalizing X d s with
  | zero =>
    simp at h
    rw [EqAdd0]
    rw [@Tensor.Permute.eq.Ite]
    simp
    split_ifs with h_d0 h_pos h_s
    ·
      subst h_d0
      simp
      have := SEqPermute (X.softmax 0) ⟨0, h⟩
      symm
      apply this.trans
      apply SEqSoftmaxS.of.SEq
      apply SEq_Cast.of.Eq
      rw [EqPermute]
    ·
      rw [SoftmaxCast.eq.Cast_Softmax.of.Eq]
      ·
        apply SEqCast.of.SEq.Eq
        ·
          rw [Permute.eq.AppendRotateTake___Drop.of.GtLength_0]
        ·
          rw [@Tensor.Permute.eq.Ite]
          simp
          split_ifs
          apply SEq_Cast.of.SEq.Eq
          ·
            rw [Permute.eq.AppendRotateTake_Add_1_Drop.GtLength_0]
          ·
            apply SoftmaxPermuteHead.as.PermuteHeadSoftmax.of.GtLength h X
      ·
        rw [Permute.eq.AppendRotateTake___Drop.of.GtLength_0]
    ·
      omega
    ·
      omega
  | succ i ih =>
    match s with
    | [] =>
      simp at h
    | s₀ :: s =>
      simp at h
      rw [AddAdd.comm] at h
      simp at h
      apply SEq.of.All_SEqGetS.Eq.GtLength_0 (by simp) (by simp)
      intro t
      have h_t := t.isLt
      simp only [GetPermute.eq.Get.of.Gt (show i + 1 > 0 by simp) d (s := s₀ :: s) (i := ⟨i + 1, by omega⟩) (j := 0)] at h_t
      simp at h_t
      rw [GetSoftmax.eq.SoftmaxGet.of.GtGet_0.Gt_0.GtLength.fin (by simp; omega) (by simp) (by grind)]
      simp
      have := GetPermute.as.PermuteGet.of.GtGet_0.LtAdd_1Length (i := i) (by simp; omega) h_t X d
      have := SEqSoftmaxS.of.SEq this (i + d)
      apply this.trans
      have ih := ih h (X.get ⟨t, by grind⟩)
      apply ih.trans
      have := GetPermute.as.PermuteGet.of.GtGet_0.LtAdd_1Length (i := i) (by simp; omega) h_t (X.softmax (i + 1)) d
      symm
      apply this.trans
      rw [GetSoftmax.eq.SoftmaxGet.of.GtGet_0.Gt_0.GtLength.fin (by simp; omega) (by simp) (by simpa)]
      rfl

@[path]
private lemma ndarray
  [Exp α]
  {i d : ℕ}
-- given
  (h : s.length > i + d)
  (X : NDArray α s) :
-- imply
  (X.permute ⟨i, by grind⟩ d).softmax (i + d) ≃ (X.softmax i).permute ⟨i, by grind⟩ d := by
-- proof
  induction i generalizing X d s with
  | zero =>
    simp at h
    rw [EqAdd0]
    rw [@Tensor.Permute.eq.Ite.ndarray]
    simp
    split_ifs with h_d0 h_pos h_s
    ·
      subst h_d0
      simp
      have := SEqPermute.ndarray (X.softmax 0) ⟨0, h⟩
      symm
      apply this.trans
      apply SEqSoftmaxS.of.SEq.ndarray
      apply SEq_Cast.of.Eq
      rw [EqPermute]
    ·
      rw [SoftmaxCast.eq.Cast_Softmax.of.Eq.ndarray]
      ·
        apply SEqCast.of.SEq.Eq
        ·
          rw [Permute.eq.AppendRotateTake___Drop.of.GtLength_0]
        ·
          rw [@Tensor.Permute.eq.Ite.ndarray]
          simp
          split_ifs
          apply SEq_Cast.of.SEq.Eq
          ·
            rw [Permute.eq.AppendRotateTake_Add_1_Drop.GtLength_0]
          ·
            apply SoftmaxPermuteHead.as.PermuteHeadSoftmax.of.GtLength.ndarray h X
      ·
        rw [Permute.eq.AppendRotateTake___Drop.of.GtLength_0]
    ·
      omega
    ·
      omega
  | succ i ih =>
    match s with
    | [] =>
      simp at h
    | s₀ :: s =>
      simp at h
      rw [AddAdd.comm] at h
      simp at h
      apply SEq.of.All_SEqGetS.Eq.GtLength_0.ndarray (by simp) (by simp)
      intro t
      have h_t := t.isLt
      simp only [GetPermute.eq.Get.of.Gt (show i + 1 > 0 by simp) d (s := s₀ :: s) (i := ⟨i + 1, by omega⟩) (j := 0)] at h_t
      simp at h_t
      have h_get := GetSoftmax.eq.SoftmaxGet.of.GtGet_0.LtAdd_1Length.ndarray (i := t) (d := i + d) (by simp; omega) t.isLt (X.permute ⟨i + 1, by omega⟩ d)
      simp only [GetElem.getElem] at h_get
      rw [show i + 1 + d = i + d + 1 by omega, h_get]
      simp
      have := GetPermute.as.PermuteGet.of.GtGet_0.LtAdd_1Length.ndarray (i := i) (by simp; omega) h_t X d
      have := SEqSoftmaxS.of.SEq.ndarray this (i + d)
      apply this.trans
      apply (ih h (X.get ⟨t, by grind⟩)).trans
      have := GetPermute.as.PermuteGet.of.GtGet_0.LtAdd_1Length.ndarray (i := i) (by simp; omega) h_t (X.softmax (i + 1)) d
      symm
      apply this.trans
      have h_get := GetSoftmax.eq.SoftmaxGet.of.GtGet_0.LtAdd_1Length.ndarray (i := t) (d := i) (by simp; omega) h_t X
      simp only [GetElem.getElem] at h_get
      rw [h_get]
      rfl


-- created on 2025-10-31
-- updated on 2027-01-01
