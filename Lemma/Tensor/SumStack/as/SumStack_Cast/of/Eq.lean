import Lemma.Tensor.GetSumStack.eq.SumStack_Get.of.GtLength_0
import Lemma.Tensor.SEq.of.All_SEqGetS.Eq.Ne_Nil
open List Tensor


@[path]
private lemma main
  [AddMonoid α]
-- given
  (h : s = s')
  (X : Fin n → Tensor α s) :
-- imply
  ∑ i < n, X[i] ≃ ∑ i < n, cast (congrArg (Tensor α) h) X[i] := by
-- proof
  if h_s : s = [] then
    subst h_s
    aesop
  else
    apply SEq.of.All_SEqGetS.Eq.Ne_Nil h_s h
    intro i
    have h_s := GtLength_0.of.Ne_Nil h_s
    have h_i : i < s[0] := by simp [← Length.eq.Get_0.of.GtLength_0 h_s (∑ i < n, X[i])]
    have := GetSumStack.eq.SumStack_Get.of.GtLength_0 h_s X ⟨i, h_i⟩
    simp at this
    erw [this]
    let X' (j : Fin n) : Tensor α s' := cast (congrArg (Tensor α) h) X[j]
    aesop

@[path]
private lemma ndarray
  [AddMonoid α]
-- given
  (h : s = s')
  (X : Fin n → NDArray α s) :
-- imply
  ([i : n] X[i]).sum 0 ≃ ([i : n] cast (congrArg (NDArray α) h) X[i]).sum 0 := by
-- proof
  subst h
  rfl


-- created on 2026-07-22
-- updated on 2026-12-25
