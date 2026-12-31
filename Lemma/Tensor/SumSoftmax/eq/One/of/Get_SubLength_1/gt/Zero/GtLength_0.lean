import Lemma.Tensor.Softmax.eq.TensorSoftmaxData
import Lemma.Tensor.Sum.eq.MkListSumData
import Lemma.Vector.SumSoftmax.eq.One
import Lemma.Tensor.EqGet1_1
import Lemma.Tensor.GetSum.as.SumGet.of.GtGet_0.Gt_0.GtLength
import Lemma.Tensor.GetSoftmax.eq.SoftmaxGet.of.GtGet_0.Gt_0.GtLength
import Init.Data.List.Nat.Prod
open Tensor Vector Bool

@[path]
private lemma main
  [ExpPos α] [IsOrderedCancelAddMonoid α]
-- given
  (h_s : s.length > 0)
  (h : s[s.length - 1] > 0)
  (X : Tensor α s) :
-- imply
  X.softmax.sum = 1 := by
-- proof
  induction s with
  | nil =>
    simp at h_s
  | cons s₀ s ih =>
    match s with
    | .nil =>
      rw [Softmax.eq.TensorSoftmaxData]
      rw [Sum.eq.MkListSumData]
      simp
      apply Eq.of.EqDataS
      simp
      ext i
      rw [EqData1'1]
      erw [Vector.EqGet1_1.of.Lt.fin (n := [].prod)]
      fin_cases i
      simp [List.Vector.get]
      simp at h
      have : NeZero (s₀ * 1) := by
        simp
        constructor
        omega
      erw [SumSoftmax.eq.One]
    | .cons s₁ s =>
      apply Eq.of.All_EqGetS (m := s₀)
      intro i
      have := GetSum.eq.Cast_SumGet.of.GtGet_0.Gt_0.GtLength (by simp) (by simp) (by simp) X.softmax (d := (s₀ :: s₁ :: s).length - 1) (i := i)
      simp at this
      erw [this]
      have := EqGet1_1.val (s := (s₀ :: s₁ :: s).eraseIdx ((s₀ :: s₁ :: s).length - 1)) (i := i) (α := α)
      simp at this
      apply EqCast.of.SEq
      erw [this]
      erw [GetSoftmax.eq.SoftmaxGet.of.GtGet_0.Gt_0.GtLength (by simp) (by simp) (by simp)]
      apply SEq.of.Eq
      apply ih (by simp) (by simp_all)

@[path]
private lemma ndarray
  [ExpPos α] [IsOrderedCancelAddMonoid α]
-- given
  (h_s : s.length > 0)
  (h : s[s.length - 1] > 0)
  (X : NDArray α s) :
-- imply
  X.softmax.sum = 1 := by
-- proof
  induction s with
  | nil =>
    simp at h_s
  | cons s₀ s ih =>
    match s with
    | .nil =>
      rw [Softmax.eq.TensorSoftmaxData.ndarray, Sum.eq.MkListSumData.ndarray]
      have : NeZero [s₀].prod := ⟨by simp at h ⊢; omega⟩
      apply congrArg NDArray.mk
      funext i
      change (List.ofFn X.data.softmax).sum = 1
      rw [List.sum_ofFn]
      simpa only [Function.sum, finsum_eq_sum_of_fintype] using Vector.SumSoftmax.eq.One.fun X.data
    | .cons s₁ s =>
      apply Eq.of.All_EqGetS.ndarray (m := s₀)
      intro i
      have h_sum := GetSum.as.SumGet.of.GtGet_0.Gt_0.GtLength.ndarray (by simp) (by simp) (by simp) X.softmax (d := s.length + 1) (i := i)
      apply Eq.of.SEq
      apply h_sum.trans
      have h_get := GetSoftmax.eq.SoftmaxGet.of.GtGet_0.Gt_0.GtLength.ndarray (d := s.length + 1) (i := i) (by simp) (by simp) X
      erw [h_get, EqGet1_1.ndarray]
      apply SEq.of.Eq
      apply ih (by simp) (by simp_all)


-- created on 2025-10-07
-- updated on 2027-01-01
