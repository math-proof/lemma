import Lemma.Tensor.EqGetUnsqueeze_0
import Lemma.Tensor.GetOfVector.eq.Get
import Lemma.Tensor.GetUnsqueeze.as.UnsqueezeGet.of.GtGet_0.Gt_0.GtLength_0
import Lemma.Tensor.SEq.of.All_SEqGetS.Eq
import Lemma.Tensor.Select.as.OfVectorMapToVector.of.GtVal_0
import Lemma.Tensor.Select_0.as.Get.of.GtLength_0
import Lemma.Tensor.ToVector.eq.MapRange_Get.of.GtLength_0
open Tensor Vector Bool


/--
attribute generated:
- [path](?lemma=Tensor.SEqSelectUnsqueeze.of.GeLength)
- [cast](?lemma=Tensor.SelectUnsqueeze.eq.Cast.of.GeLength)
-/
@[path, cast]
private lemma main
-- given
  (h_dim : s.length ≥ d)
  (X : Tensor α s) :
-- imply
  (X.unsqueeze d).select ⟨d, by rw [List.LengthInsertIdx.eq.Add1Length.of.GeLength h_dim]; omega⟩ ⟨0, by simp⟩ ≃ X := by
-- proof
  induction d generalizing s X with
  | zero =>
    rw [Select_0.eq.Cast_Get.of.GtLength_0]
    have := EqGetUnsqueeze_0.fin X
    simp at this ⊢
    rw [this]
    rfl
  | succ d ih =>
    match s with
    | [] =>
      contradiction
    | s₀ :: s =>
      rw [Select.eq.Cast_OfVectorMapToVector.of.GtVal_0 (by grind) (i := ⟨0, by grind⟩)]
      simp
      apply SEqCast.of.SEq.Eq (by grind)
      erw [ToVector.eq.MapRange_Get.of.GtLength_0]
      ·
        simp
        apply SEq.of.All_SEqGetS.Eq
        ·
          simp
        ·
          intro i
          rw [GetOfVector.eq.Get]
          simp only [GetElem.getElem]
          have h := GetUnsqueeze.eq.Cast_UnsqueezeGet.of.GtGet_0.Gt_0.GtLength_0.fin (by simp) (by simp) (by simp) X (s := s₀ :: s) (d := d + 1) (i := (List.Vector.range s₀)[i])
          simp at h
          rw [GetMap.eq.UFnGet.fin]
          erw [GetMap.eq.UFnGet.fin]
          erw [h]
          simp at h_dim
          apply (ih h_dim (X.get (List.Vector.range s₀)[i])).trans
          simp [GetElem.getElem]
          rw [Vector.EqGetRange.fin]
          rfl
      ·
        simp

@[path, cast]
private lemma ndarray
-- given
  (h_dim : s.length ≥ d)
  (X : NDArray α s) :
-- imply
  (X.unsqueeze d).select ⟨d, by rw [List.LengthInsertIdx.eq.Add1Length.of.GeLength h_dim]; omega⟩ ⟨0, by simp⟩ ≃ X := by
-- proof
  induction d generalizing s X with
  | zero =>
    rw [Select_0.eq.Cast_Get.of.GtLength_0.ndarray]
    have := EqGetUnsqueeze_0.ndarray X
    simp only [GetElem.getElem] at this
    simp at this ⊢
    rw [this]
    rfl
  | succ d ih =>
    match s with
    | [] =>
      contradiction
    | s₀ :: s =>
      rw [Select.eq.Cast_OfVectorMapToVector.of.GtVal_0.ndarray (by grind) (i := ⟨0, by grind⟩)]
      simp
      apply SEqCast.of.SEq.Eq (by grind)
      erw [ToVector.eq.MapRange_Get.of.GtLength_0.ndarray]
      ·
        simp
        apply SEq.of.All_SEqGetS.Eq.ndarray
        ·
          simp
        ·
          intro i
          rw [GetOfVector.eq.Get.ndarray]
          simp only [GetElem.getElem]
          have h := GetUnsqueeze.eq.Cast_UnsqueezeGet.of.GtGet_0.Gt_0.GtLength_0.ndarray (by simp) (by simp) (by simp) X (s := s₀ :: s) (d := d + 1) (i := i)
          simp at h
          simp only [GetElem.getElem] at h
          simp only [Function.map, Function.range]
          erw [h]
          simp at h_dim
          apply (ih h_dim (X.get i)).trans
          simp
          rfl
      ·
        simp


-- created on 2025-10-07
-- updated on 2026-12-24
