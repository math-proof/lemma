import Lemma.Tensor.GetPermute.as.PermuteGet.of.GtGet_0.LtAdd_1Length
import Notation.Data.Tensor.Permute
import Lemma.List.EraseIdxCons.eq.EraseIdx_Sub_1.of.Gt_0
import Lemma.Nat.Lt.of.LtAdd
import Lemma.List.PermuteCons.eq.Cons_Permute
import Lemma.List.EraseIdxPermute.eq.EraseIdx.of.GtLength_Add
import Lemma.List.Permute.eq.AppendRotateTake___Drop.of.GtLength_0
import Lemma.Nat.EqAdd0
import Lemma.Tensor.SumCast.as.Sum.of.Eq
import Lemma.Tensor.SumPermuteHead.as.Sum_0.of.GtLength
import Def.Data.Tensor.Shape
open Bool List Nat Tensor


@[path]
private lemma main
  [AddCommMonoid α]
  {i d : ℕ}
-- given
  (h : s.length > i + d)
  (X : Tensor α s) :
-- imply
  (X.permute ⟨i, by grind⟩ d).sum (i + d) ≃ X.sum i := by
-- proof
  induction i generalizing X d s with
  | zero =>
    simp at h
    rw [EqAdd0]
    simp [@Tensor.Permute.eq.Ite]
    split_ifs with h_d0 h_pos h_s
    .
      subst h_d0
      apply SEqSumS.of.SEq
      apply SEqCast.of.Eq
      simp [EqPermute]
    .
      rw [SumCast.eq.Cast_Sum.of.Eq]
      .
        apply SEqCast.of.SEq.Eq
        ·
          rw [Permute.eq.AppendRotateTake___Drop.of.GtLength_0]
        ·
          apply SumPermuteHead.as.Sum_0.of.GtLength h X
      .
        rw [Permute.eq.AppendRotateTake___Drop.of.GtLength_0]
    .
      omega
    .
      omega
  | succ i ih =>
    match s with
    | [] =>
      simp at h
    | s₀ :: s =>
      simp at h
      rw [AddAdd.comm] at h
      simp at h
      have h_length_gt : (s₀ :: s).length > i + 1 + d := by omega
      have h_length_gt := EraseIdxPermute.eq.EraseIdx.of.GtLength_Add h_length_gt
      have h_length_gt_i := Lt.of.LtAdd.left h
      apply SEq.of.All_SEqGetS.Eq.GtLength_0
      .
        intro t
        have h_t := t.isLt
        simp at h_length_gt
        simp [h_length_gt] at h_t
        rw [GetSum.eq.Cast_SumGet.of.GtGet_0.Gt_0.GtLength.fin (by simp; omega) (by simp) (by simpa)]
        apply SEqCast.of.SEq.Eq
        .
          rw [PermuteCons.eq.Cons_Permute (i := ⟨i, by omega⟩)]
          rw [EraseIdxCons.eq.EraseIdx_Sub_1.of.Gt_0 (by simp)]
          simp
        .
          rw [GetSum.eq.Cast_SumGet.of.GtGet_0.Gt_0.GtLength.fin (by simpa) (by simp) (by simpa)]
          apply SEq_Cast.of.SEq.Eq (by simp)
          rw [show i + 1 + d - 1 = i + d by simp]
          have := GetPermute.as.PermuteGet.of.GtGet_0.LtAdd_1Length (i := i) (by simpa) h_t X d
          have := SEqSumS.of.SEq this (i + d)
          apply this.trans
          apply ih h (X.get ⟨t, GtLength.of.GtLength_0 (s := s₀ :: s) (by simp) X ⟨t, by simpa⟩⟩)
          rw [LengthEraseIdx.eq.SubLength_1.of.GtLength (by simp; omega)]
          simp
          omega
      .
        rw [h_length_gt]

@[path]
private lemma ndarray
  [AddCommMonoid α]
  {i d : ℕ}
-- given
  (h : s.length > i + d)
  (X : NDArray α s) :
-- imply
  (X.permute ⟨i, by grind⟩ d).sum (i + d) ≃ X.sum i := by
-- proof
  induction i generalizing X d s with
  | zero =>
    simp at h
    rw [EqAdd0]
    simp [@Tensor.Permute.eq.Ite.ndarray]
    split_ifs with h_d0 h_pos h_s
    .
      subst h_d0
      apply SEqSumS.of.SEq.ndarray
      apply SEqCast.of.Eq
      simp [EqPermute]
    .
      rw [SumCast.eq.Cast_Sum.of.Eq.ndarray]
      .
        apply SEqCast.of.SEq.Eq
        ·
          rw [Permute.eq.AppendRotateTake___Drop.of.GtLength_0]
        ·
          apply SumPermuteHead.as.Sum_0.of.GtLength.ndarray h X
      .
        rw [Permute.eq.AppendRotateTake___Drop.of.GtLength_0]
    .
      omega
    .
      omega
  | succ i ih =>
    match s with
    | [] =>
      simp at h
    | s₀ :: s =>
      simp at h
      rw [AddAdd.comm] at h
      simp at h
      have h_length_gt : (s₀ :: s).length > i + 1 + d := by omega
      have h_length_gt := EraseIdxPermute.eq.EraseIdx.of.GtLength_Add h_length_gt
      have h_length_gt_i := Lt.of.LtAdd.left h
      apply SEq.of.All_SEqGetS.Eq.GtLength_0.ndarray
      .
        intro t
        have h_t := t.isLt
        simp at h_length_gt
        simp [h_length_gt] at h_t
        have h_get : ↑t < ((X.permute ⟨i + 1, by simp; omega⟩ d).sum (i + 1 + d)).length := by
          have := t.isLt
          rwa [Length.eq.Get_0.of.GtLength_0.ndarray (by rw [h_length_gt]; simp)]
        change ((X.permute ⟨i + 1, by simp; omega⟩ d).sum (i + 1 + d))[↑t]'h_get ≃
          (X.sum (i + 1))[↑t]'(by simp [NDArray.length, h_t])
        erw [GetSum.eq.Cast_SumGet.of.GtGet_0.Gt_0.GtLength.ndarray (by simp; omega) (by simp) (by simpa)]
        apply SEqCast.of.SEq.Eq
        .
          rw [PermuteCons.eq.Cons_Permute (i := ⟨i, by omega⟩)]
          rw [EraseIdxCons.eq.EraseIdx_Sub_1.of.Gt_0 (by simp)]
          simp
        .
          erw [GetSum.eq.Cast_SumGet.of.GtGet_0.Gt_0.GtLength.ndarray (by simpa) (by simp) (by simpa)]
          apply SEq_Cast.of.SEq.Eq (by simp)
          rw [show i + 1 + d - 1 = i + d by simp]
          have := GetPermute.as.PermuteGet.of.GtGet_0.LtAdd_1Length.ndarray (i := i) (by simpa) h_t X d
          have := SEqSumS.of.SEq.ndarray this (i + d)
          apply this.trans
          apply ih h (X.get ⟨t, GtLength.of.GtLength_0.ndarray (s := s₀ :: s) (by simp) X ⟨t, by simpa⟩⟩)
      .
        rw [h_length_gt]


-- created on 2025-10-31
-- updated on 2026-12-30
