import Lemma.Tensor.GetSum.eq.Sum_Get.of.GtLength_0
import Lemma.Tensor.SEq.of.All_SEqGetS.Eq.Ne_Nil
open Tensor List


@[path]
private lemma main
  [AddCommMonoid α]
  [DecidableEq ι]
-- given
  (h : s = s')
  (S : Finset ι)
  (X : ι → Tensor α s) :
-- imply
  ∑ i ∈ S, X i ≃ ∑ i ∈ S, cast (congrArg (Tensor α) h) (X i) := by
-- proof
  if h_s : s = [] then
    subst h_s
    aesop
  else
    apply SEq.of.All_SEqGetS.Eq.Ne_Nil h_s h
    intro i
    have h_s := GtLength_0.of.Ne_Nil h_s
    have h_i : i < s[0] := by simp [← Length.eq.Get_0.of.GtLength_0 h_s (∑ i ∈ S, X i)]
    rw [GetSum.eq.Sum_Get.of.GtLength_0 h_s X ⟨i, h_i⟩]
    let X' (j : ι) : Tensor α s' := cast (congrArg (Tensor α) h) (X j)
    have := GetSum.eq.Sum_Get.of.GtLength_0 (h ▸ h_s) X' ⟨i, h ▸ h_i⟩
    aesop

@[path]
private lemma ndarray
  [AddCommMonoid α]
  [DecidableEq ι]
-- given
  (h : s = s')
  (S : Finset ι)
  (X : ι → NDArray α s) :
-- imply
  ∑ i ∈ S, X i ≃ ∑ i ∈ S, cast (congrArg (NDArray α) h) (X i) := by
-- proof
  subst h
  rfl

@[path]
private lemma fin
  [AddCommMonoid α]
-- given
  (h : s = s')
  (X : Fin n → Tensor α s) :
-- imply
  ∑ i : Fin n, X[i] ≃ ∑ i : Fin n, cast (congrArg (Tensor α) h) X[i] := by
-- proof
  apply main h

@[path]
private lemma ndarray_fin
  [AddCommMonoid α]
-- given
  (h : s = s')
  (X : Fin n → NDArray α s) :
-- imply
  ∑ i : Fin n, X[i] ≃ ∑ i : Fin n, cast (congrArg (NDArray α) h) X[i] := by
-- proof
  apply ndarray h


-- created on 2025-11-06
-- updated on 2026-12-24
