import Lemma.List.EqGetCons
import Lemma.List.GetTail.eq.Get_Add_1.of.GtLengthTail
import Lemma.List.EraseIdx.eq.Cons_EraseIdxTail.of.GtLength_0
import Lemma.Tensor.Cast_Sum.eq.Sum_Cast.of.Eq
import Lemma.Tensor.EqGetStack.of.Lt
import Lemma.Tensor.Stack.of.All_Eq
import Lemma.Tensor.GetSelect.as.SelectGet.of.GtGet_0.GtGet_Add_1.LtAdd_1Length
import Lemma.Tensor.GtLength.of.GtLength
import Lemma.Tensor.SEq.of.All_SEqGetS.Eq.GtLength_0
import Lemma.Tensor.SEqSumS.of.All_SEq.Eq.Eq
import Lemma.Tensor.Select_0.as.Get.of.GtLength_0
import Lemma.Tensor.Sum.as.Stack_Sum.of.GtLength
import Lemma.Tensor.Sum_0.as.Sum_Get.of.GtLength_0
import Def.FunctionFin_Tensor.Tensor_Cons
open Bool List Nat Tensor


@[path]
private lemma main
  [AddCommMonoid α]
-- given
  (h : s.length > i)
  (X : Tensor α s) :
-- imply
  X.sum i = ∑ k : Fin s[i], X.select ⟨i, h⟩ k := by
-- proof
  induction i generalizing s X with
  | zero =>
    simp [Select_0.eq.Cast_Get.of.GtLength_0 h]
    rw [Sum_0.eq.Cast_Sum_Get.of.GtLength_0.fin h]
    apply Cast_Sum.eq.Sum_Cast.of.Eq
    simp
  | succ i ih =>
    have h_i := Lt_Sub.of.LtAdd h
    have h_lt_length_tail : i < s.tail.length := by simpa
    rw [Sum.eq.Cast_Stack_Sum.of.GtLength (by grind)]
    apply EqCast.of.SEq
    rw [Stack.of.All_Eq.fin (f := fun t : Fin s[0] => (X[t]'(by apply GtLength.of.GtLength_0)).sum i) (g := fun t : Fin s[0] => ∑ k, (X[t]'(by apply GtLength.of.GtLength_0)).select ⟨i, h_lt_length_tail⟩ k)]
    ·
      apply SEq.of.All_SEqGetS.Eq.GtLength_0
      ·
        intro t
        have h_t := t.isLt
        simp
        have h_s := Gt_0.of.Gt h
        have h_t : t < s[0] := by
          simp only [GetElem.getElem] at h_t
          have := EqGetCons.fin (s.get ⟨0, by grind⟩) (s.tail.eraseIdx i)
          simp only [this] at h_t
          grind
        have := EqGetStack.of.Lt.fin h_t (fun j : Fin s[0] => ∑ k, (X[j]'(GtLength.of.GtLength h X j)).select ⟨i, h_lt_length_tail⟩ k)
        simp at this
        rw [this]
        rw [GetSum.eq.Sum_Get.of.GtLength_0.fin _ (fun k : Fin s[i + 1] => X.select ⟨i + 1, h⟩ k) ⟨t, _⟩]
        ·
          simp only [GetElem.getElem]
          simp
          apply SEqSumS.of.All_SEq.Eq.Eq
          ·
            apply EraseIdxTail.eq.TailEraseIdx.of.Lt_SubLength_1 h_i
          ·
            intro l
            apply SelectGet.as.GetSelect.of.GtGet_0.GtGet_Add_1.LtAdd_1Length h
              (by simpa [GetTail.eq.Get_Add_1.of.GtLengthTail h_lt_length_tail] using l.isLt)
              h_t
          ·
            simp
        ·
          rw [LengthEraseIdx.eq.SubLength_1.of.GtLength (by simpa)]
          apply Gt_0.of.Gt h_i
        ·
          rwa [GetEraseIdx.eq.Get.of.Gt.GtLength (by simpa) (by simp)]
      ·
        rw [EraseIdx.eq.Cons_EraseIdxTail.of.GtLength_0]
    ·
      intro j
      apply ih

private lemma ndarray_sum_get_select
  [AddCommMonoid α]
  {s : List ℕ}
  {i : ℕ}
-- given
  (h : i + 1 < s.length)
  (h_tail : i < s.tail.length)
  (X : NDArray α s)
  (t : Fin s[0]) :
-- imply
  (∑ k : Fin s[i + 1],
    (X.select ⟨i + 1, h⟩ ⟨k.val, k.isLt⟩).get
      ⟨t.val, by simpa only [LengthSelect.eq.Get_0.of.GtGet.GtLength.Gt_0.ndarray (by omega) h k.isLt X] using t.isLt⟩) ≃
    ∑ k : Fin s.tail[i],
      (X.get ⟨t.val, by simpa only [Length.eq.Get_0.of.GtLength_0.ndarray (by grind) X] using t.isLt⟩).select
        ⟨i, h_tail⟩ k := by
-- proof
  let A : Fin s[i + 1] → NDArray α (s.eraseIdx (i + 1)).tail :=
    fun k => (X.select ⟨i + 1, h⟩ ⟨k.val, k.isLt⟩).get
      ⟨t.val, by simpa only [LengthSelect.eq.Get_0.of.GtGet.GtLength.Gt_0.ndarray (by omega) h k.isLt X] using t.isLt⟩
  let B : Fin s.tail[i] → NDArray α (s.tail.eraseIdx i) :=
    fun k => (X.get ⟨t.val, by simpa only [Length.eq.Get_0.of.GtLength_0.ndarray (by grind) X] using t.isLt⟩).select
      ⟨i, h_tail⟩ k
  apply SEqSumS.of.All_SEq.Eq.Eq.ndarray (X := A) (Y := B)
    (EraseIdxTail.eq.TailEraseIdx.of.Lt_SubLength_1 (Lt_Sub.of.LtAdd h)).symm
    (GetTail.eq.Get_Add_1.of.GtLengthTail h_tail).symm
  intro k
  exact GetSelect.as.SelectGet.of.GtGet_0.GtGet_Add_1.LtAdd_1Length.ndarray
    (d := i) (i := k.val) (h_d := h) (h_i := k.isLt) (h_j := t.isLt) (X := X)

@[path]
private lemma ndarray
  [AddCommMonoid α]
-- given
  (h : s.length > i)
  (X : NDArray α s) :
-- imply
  X.sum i = ∑ k : Fin s[i], X.select ⟨i, h⟩ k := by
-- proof
  induction i generalizing s X with
  | zero =>
    cases s with
    | nil =>
      simp at h
    | cons n s =>
      rw [Sum_0.eq.Sum_Get.ndarray X]
      apply Finset.sum_congr rfl
      intro k _
      have hs := Select_0.eq.Cast_Get.of.GtLength_0.ndarray h X k
      refine Eq.trans ?_ hs.symm
      simp only [GetElem.getElem, NDArray.get]
      exact (eq_of_heq (cast_heq _ _)).symm
  | succ i ih =>
    have h_i := Lt_Sub.of.LtAdd h
    have h_lt_length_tail : i < s.tail.length := by simpa
    rw [Sum.eq.Cast_Stack_Sum.of.GtLength.ndarray (by grind)]
    apply EqCast.of.SEq
    rw [Stack.of.All_Eq.ndarray_fin
      (f := fun t : Fin s[0] =>
        (X[t]'(GtLength.of.GtLength_0.ndarray (Nat.zero_lt_of_lt h) X t)).sum i)
      (g := fun t : Fin s[0] =>
        ∑ k, (X[t]'(GtLength.of.GtLength_0.ndarray (Nat.zero_lt_of_lt h) X t)).select
          ⟨i, h_lt_length_tail⟩ k)]
    ·
      apply SEq.of.All_SEqGetS.Eq.GtLength_0.ndarray (by simp)
        (EraseIdx.eq.Cons_EraseIdxTail.of.GtLength_0 (by grind) i).symm
      intro t
      have h_t := t.isLt
      have h_get_stack := EqGetStack.of.Lt.ndarray h_t
        (fun j : Fin s[0] =>
          ∑ k, (X[j]'(GtLength.of.GtLength_0.ndarray (Nat.zero_lt_of_lt h) X j)).select
            ⟨i, h_lt_length_tail⟩ k)
      simp only [GetElem.getElem] at h_get_stack
      erw [h_get_stack]
      have h_len : (s.eraseIdx (i + 1)).length > 0 := by
        rw [LengthEraseIdx.eq.SubLength_1.of.GtLength (by simpa)]
        exact Gt_0.of.Gt h_i
      have h_get : t.val < (s.eraseIdx (i + 1))[0] := by
        grind
      erw [GetSum.eq.Sum_Get.of.GtLength_0.ndarray_fin h_len
        (fun k : Fin s[i + 1] => X.select ⟨i + 1, h⟩ k) ⟨t.val, h_get⟩]
      exact SEq.symm (ndarray_sum_get_select h h_lt_length_tail X t)
    ·
      intro j
      apply ih


-- created on 2025-11-07
-- updated on 2026-12-26
