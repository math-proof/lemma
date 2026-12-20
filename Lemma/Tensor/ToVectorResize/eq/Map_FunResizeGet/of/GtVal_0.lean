import Lemma.Nat.LtVal
import Lemma.List.GetSet.eq.Get.of.Gt.GtLength
import Lemma.Tensor.GetToVector.eq.Get.of.GtLength_0
import Lemma.Bool.EqCast.of.SEq
import Lemma.Tensor.GetResize.as.ResizeGet.of.GtGet_0.GtVal_0
import Lemma.Bool.SEqCast.of.Eq
import Lemma.Vector.EqGetRange
open Tensor List Vector Bool Nat Fin


@[path]
private lemma main
  [Zero α]
  {d : Fin s.length}
-- given
  (h : d.val > 0)
  (X : Tensor α s)
  (n : ℕ) :
-- imply
  let s₀ := (s.set d n).headD 1
  have h_s := Gt_0 d
  have h_s₀ : s₀ = s.headD 1 := by
    simp only [s₀]
    repeat rw [HeadD.eq.Get_0.of.GtLength_0 (by grind)]
    apply GetSet.eq.Get.of.Gt.GtLength h_s h
  have h_head := HeadD.eq.Get_0.of.GtLength_0 h_s 1
  have h_d_1 : d - 1 < s.tail.length := by
    simp
    apply LtSubS.of.Lt.Le (by linarith) (by simp)
  (X.resize d n).toVector = (List.Vector.range s₀).map fun i =>
    have hi := LtVal i
    have : i < (X.resize d n).length := by
      rw [LengthResize.eq.Length.of.GtVal_0 h X n, Length.eq.Get_0.of.GtLength_0 h_s]
      rwa [← h_head, ← h_s₀]
    have hi' : i < X.length := by
      rwa [← LengthResize.eq.Length.of.GtVal_0 h X n]
    cast (by congr; simp; congr; repeat apply EqAddSub.of.Ge (by linarith))
      ((X.get ⟨i, hi'⟩).resize ⟨d - 1, h_d_1⟩ n) := by
-- proof
  intro s₀ h_s h_s₀ h_head h_d_1
  ext i
  simp
  rw [GetToVector.eq.Get.of.GtLength_0.headD (by simpa)]
  apply Eq_Cast.of.SEq
  simp
  have hi := i.isLt
  simp only [HeadD.eq.Get_0.of.GtLength_0 (by simp_all) (s := s.set d n)] at hi
  rw [GetSet.eq.Get_0.of.Gt_0.GtLength_0 (by assumption) (by assumption)] at hi
  have h_eq := GetResize.eq.Cast_ResizeGet.of.GtGet_0.GtVal_0 h hi X n
  simp at h_eq
  simp only [GetElem.getElem] at h_eq
  rw [h_eq]
  conv_rhs => rw [EqGetRange.fin (⟨i, by grind⟩ : Fin s₀)]
  apply SEqCast.of.Eq
  rw [TailSet.eq.SetTail.of.Gt_0 (by assumption)]

@[path]
private lemma ndarray
  [Zero α]
  {d : Fin s.length}
-- given
  (h : d.val > 0)
  (X : NDArray α s)
  (n : ℕ) :
-- imply
  let s₀ := (s.set d n).headD 1
  have h_s := Gt_0 d
  have h_s₀ : s₀ = s.headD 1 := by
    simp only [s₀]
    repeat rw [HeadD.eq.Get_0.of.GtLength_0 (by grind)]
    apply GetSet.eq.Get.of.Gt.GtLength h_s h
  have h_head := HeadD.eq.Get_0.of.GtLength_0 h_s 1
  have h_d_1 : d - 1 < s.tail.length := by
    simp
    apply LtSubS.of.Lt.Le (by linarith) (by simp)
  (X.resize d n).toVector = fun i =>
    have hi := LtVal i
    have : i < (X.resize d n).length := by
      rw [LengthResize.eq.Length.of.GtVal_0.ndarray h X n, Length.eq.Get_0.of.GtLength_0.ndarray h_s]
      rwa [← h_head, ← h_s₀]
    have hi' : i < X.length := by
      rwa [← LengthResize.eq.Length.of.GtVal_0.ndarray h X n]
    cast (by congr; simp; congr; repeat apply EqAddSub.of.Ge (by linarith))
      ((X.get ⟨i, hi'⟩).resize ⟨d - 1, h_d_1⟩ n) := by
-- proof
  intro s₀ h_s h_s₀ h_head h_d_1
  funext i
  simp
  rw [GetToVector.eq.Get.of.GtLength_0.ndarray_headD (by simpa)]
  apply Eq_Cast.of.SEq
  simp
  have hi := i.isLt
  simp only [HeadD.eq.Get_0.of.GtLength_0 (by simp_all) (s := s.set d n)] at hi
  rw [GetSet.eq.Get_0.of.Gt_0.GtLength_0 (by assumption) (by assumption)] at hi
  have h_eq := Eq_Cast.of.SEq (GetResize.as.ResizeGet.of.GtGet_0.GtVal_0.ndarray h hi X n)
  simp at h_eq
  simp only [GetElem.getElem] at h_eq
  rw [h_eq]
  apply SEqCast.of.Eq
  rw [TailSet.eq.SetTail.of.Gt_0 (by assumption)]


-- created on 2026-07-30
-- updated on 2026-12-20
