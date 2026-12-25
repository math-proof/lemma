import Lemma.Vector.CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
import Lemma.Tensor.SEqSumS.of.All_SEq.Gt_0
import Lemma.Tensor.Sum_0.as.Sum_Get.of.GtLength_0
open Bool Tensor Vector


@[path]
private lemma main
  [AddCommMonoid α]
  {X : Tensor α s}
  {Y : Tensor α s'}
-- given
  (h_length : s.length > 0)
  (h_s : s = s')
  (h : ∀ i : Fin s[0], X.get ⟨i, by apply GtLength.of.GtLength_0 h_length⟩ ≃ Y.get ⟨i, by apply GtLength.of.GtLength_0 (h_s ▸ h_length) Y ⟨i, by grind⟩⟩) :
-- imply
  X.sum 0 ≃ Y.sum 0 := by
-- proof
  have h_length' := h_s ▸ h_length
  rw [Sum_0.eq.Cast_Sum_Get.of.GtLength_0.fin (by assumption)]
  conv_rhs => rw [Sum_0.eq.Cast_Sum_Get.of.GtLength_0.fin (by assumption)]
  apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
  repeat simp
  if h₀ : s[0] = 0 then
    match s with
    | [] =>
      contradiction
    | s₀ :: s =>
      aesop
  else
    have := SEqSumS.of.All_SEq.Gt_0
      (m := s[0])
      (X := fun i : Fin s[0] => X.get ⟨i, GtLength.of.GtLength_0 h_length X i⟩)
      (Y := fun i : Fin s[0] =>
        let j : Fin s'[0] := ⟨i, by grind⟩
        Y.get ⟨j, GtLength.of.GtLength_0 (h_s ▸ h_length) Y j⟩)
      (by omega) h
    aesop

@[path]
private lemma ndarray
  [AddCommMonoid α]
  {X : NDArray α s}
  {Y : NDArray α s'}
-- given
  (h_length : s.length > 0)
  (h_s : s = s')
  (h : ∀ i : Fin s[0], X.get ⟨i, by apply GtLength.of.GtLength_0.ndarray h_length⟩ ≃ Y.get ⟨i, by apply GtLength.of.GtLength_0.ndarray (h_s ▸ h_length) Y ⟨i, by grind⟩⟩) :
-- imply
  X.sum 0 ≃ Y.sum 0 := by
-- proof
  subst h_s
  cases s with
  | nil =>
    simp at h_length
  | cons n s =>
    if h₀ : n = 0 then
      subst h₀
      rw [Sum_0.eq.Sum_Get.ndarray X, Sum_0.eq.Sum_Get.ndarray Y]
      simp
      exact ⟨rfl, HEq.rfl⟩
    else
      have h_sum := SEqSumS.of.All_SEq.Gt_0.ndarray
        (m := n)
        (X := fun i : Fin n => X.get i)
        (Y := fun i : Fin n => Y.get i)
        (by omega) h
      rwa [Sum_0.eq.Sum_Get.ndarray X, Sum_0.eq.Sum_Get.ndarray Y]


-- created on 2025-11-06
-- updated on 2026-12-25
