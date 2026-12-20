import Lemma.Tensor.GetSelect_1.as.Get.of.Lt.GtGet_0.GtLength_0
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.GetSelect_1.as.Get.of.GtGet_0.GtGet_1.GtLength_1)
- [cast](?lemma=Tensor.GetSelect_1.eq.Cast_Get.of.GtGet_0.GtGet_1.GtLength_1)
-/
@[path, cast]
private lemma main
-- given
  (h_s : s.length > 1)
  (h_i : i < s[1])
  (h_j : j < s[0])
  (X : Tensor α s) :
-- imply
  (X.select ⟨1, by grind⟩ ⟨i, by grind⟩).get ⟨j, by simp [LengthSelect.eq.Get_0.of.GtGet.GtLength.Gt_0]; grind⟩ ≃ (X.get ⟨j, by rwa [Length.eq.Get_0.of.GtLength_0]⟩).get ⟨i, by simp_all [LengthGet.eq.Get_0.of.GtGet_0.GtLength_1]⟩ := by
-- proof
  match s with
  | [] =>
    contradiction
  | n :: s =>
    apply GetSelect_1.as.Get.of.Lt.GtGet_0.GtLength_0
    case h_s => exact Nat.lt_of_succ_lt_succ h_s
    case h_i => exact h_i
    case h_j => exact h_j

@[path, cast]
private lemma ndarray
-- given
  (h_s : s.length > 1)
  (h_i : i < s[1])
  (h_j : j < s[0])
  (X : NDArray α s) :
-- imply
  (X.select ⟨1, by grind⟩ ⟨i, by grind⟩).get ⟨j, by simp [LengthSelect.eq.Get_0.of.GtGet.GtLength.Gt_0.ndarray]; grind⟩ ≃ (X.get ⟨j, by rwa [Length.eq.Get_0.of.GtLength_0.ndarray]⟩).get ⟨i, by simp_all [LengthGet.eq.Get_0.of.GtGet_0.GtLength_1.ndarray]⟩ := by
-- proof
  match s with
  | [] =>
    contradiction
  | n :: s =>
    apply GetSelect_1.as.Get.of.Lt.GtGet_0.GtLength_0.ndarray
    case h_s => exact Nat.lt_of_succ_lt_succ h_s
    case h_i => exact h_i
    case h_j => exact h_j


-- created on 2025-11-14
-- updated on 2026-12-20
