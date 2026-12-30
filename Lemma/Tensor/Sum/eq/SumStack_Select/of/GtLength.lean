import Lemma.List.EqGetCons
import Lemma.List.GetTail.eq.Get_Add_1.of.GtLengthTail
import Lemma.List.EraseIdx.eq.Cons_EraseIdxTail.of.GtLength_0
import Lemma.Tensor.Cast_SumStack.eq.SumStack_Cast.of.Eq
import Lemma.Tensor.EqGetStack.of.Lt
import Lemma.Tensor.Stack.of.All_Eq
import Lemma.Tensor.GetSelect.as.SelectGet.of.GtGet_0.GtGet_Add_1.LtAdd_1Length
import Lemma.Tensor.GtLength.of.GtLength
import Lemma.Tensor.SEq.of.All_SEqGetS.Eq.GtLength_0
import Lemma.Tensor.SEqSumSStack.of.All_SEq.Eq.Eq
import Lemma.Tensor.Select_0.as.Get.of.GtLength_0
import Lemma.Tensor.Sum.as.Stack_Sum.of.GtLength
import Lemma.Tensor.Sum.eq.Zero.of.Eq0Get.GtLength
import Lemma.Tensor.Sum_0.as.SumStack_Get.of.GtLength_0
import Def.FunctionFin_Tensor.Tensor_Cons
open Bool List Nat Tensor
set_option maxHeartbeats 400000


@[path]
private lemma main
  [AddMonoid α]
-- given
  (h : s.length > i)
  (X : Tensor α s) :
-- imply
  X.sum i = ∑ k < s[i], X.select ⟨i, h⟩ k := by
-- proof
  if h_i : s[i] = 0 then
    exact (Sum.eq.Zero.of.Eq0Get.GtLength h h_i X).trans
      (Sum.eq.Zero.of.EqGet_0'0.GtLength_0 (s := s[i] :: s.eraseIdx i)
        (by simp) (by simp; exact h_i) _).symm
  else
    induction i generalizing s X with
    | zero =>
      rw [Sum_0.eq.Cast_SumStack_Get.of.GtLength_0.fin h]
      apply Eq.trans
      ·
        exact Cast_SumStack.eq.SumStack_Cast.of.Eq (n := s[0]) (s := s.tail)
          (s' := s.eraseIdx 0) (by simp) (fun k => X.get ⟨k, by simp [Length.eq.Get_0.of.GtLength_0 h]⟩)
      ·
        change
          ([i < s[0]] cast (congrArg (Tensor α) (by simp) : Tensor α s.tail = Tensor α (s.eraseIdx 0))
            (X.get ⟨i, by simp [Length.eq.Get_0.of.GtLength_0 h]⟩)).sum 0 =
          ([k < s[0]] X.select ⟨0, h⟩ k).sum 0
        apply congrArg (fun Y : Tensor α (s[0] :: s.eraseIdx 0) => Y.sum 0)
        exact Stack.of.All_Eq.fin fun k => (Select_0.eq.Cast_Get.of.GtLength_0 h X k).symm
    | succ i ih =>
      have h_i := Lt_Sub.of.LtAdd h
      have h_lt_length_tail : i < s.tail.length := by simpa
      rw [Sum.eq.Cast_Stack_Sum.of.GtLength (by grind)]
      apply EqCast.of.SEq
      rw [Stack.of.All_Eq.fin (f := fun t : Fin s[0] => (X[t]'(by apply GtLength.of.GtLength_0)).sum i) (g := fun t : Fin s[0] => ∑ k < s[i + 1], (X[t]'(by apply GtLength.of.GtLength_0)).select ⟨i, h_lt_length_tail⟩ ⟨k, by grind⟩)]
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
          have := EqGetStack.of.Lt.fin h_t (fun j : Fin s[0] => ∑ k < s[i + 1], (X[j]'(GtLength.of.GtLength h X j)).select ⟨i, h_lt_length_tail⟩ ⟨k, by grind⟩)
          simp at this
          rw [this]
          erw [GetSumStack.eq.SumStack_Get.of.GtLength_0 _ (fun k : Fin s[i + 1] => X.select ⟨i + 1, h⟩ k) ⟨t, _⟩]
          ·
            simp only [GetElem.getElem]
            simp
            apply SEqSumSStack.of.All_SEq.Eq.Eq
            ·
              apply EraseIdxTail.eq.TailEraseIdx.of.Lt_SubLength_1 h_i
            ·
              intro l
              apply SelectGet.as.GetSelect.of.GtGet_0.GtGet_Add_1.LtAdd_1Length h _ h_t
              simp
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
        have h_j := GtLength.of.GtLength h X j
        rw [ih (by grind) X[j] (by grind)]
        apply Eq.of.SEq
        simp
        apply SEqSumSStack.of.All_SEq.Eq.Gt_0
        ·
          simp
          grind
        ·
          intro t
          rfl
        ·
          simp

private lemma ndarray_sum_get_select
  [AddMonoid α]
  {s : List ℕ}
  {i : ℕ}
-- given
  (h : i + 1 < s.length)
  (h_tail : i < s.tail.length)
  (X : NDArray α s)
  (t : Fin s[0]) :
-- imply
  (([k : s[i + 1]]
    (X.select ⟨i + 1, h⟩ ⟨k.val, k.isLt⟩).get
      ⟨t.val, by simpa only [LengthSelect.eq.Get_0.of.GtGet.GtLength.Gt_0.ndarray (by omega) h k.isLt X] using t.isLt⟩).sum 0) ≃
    (([k : s[i + 1]]
      (X.get ⟨t.val, by simpa only [Length.eq.Get_0.of.GtLength_0.ndarray (by grind) X] using t.isLt⟩).select
        ⟨i, h_tail⟩ ⟨k.val, by simp [GetTail.eq.Get_Add_1.of.GtLengthTail h_tail]⟩).sum 0) := by
-- proof
  let A : Fin s[i + 1] → NDArray α (s.eraseIdx (i + 1)).tail :=
    fun k => (X.select ⟨i + 1, h⟩ ⟨k.val, k.isLt⟩).get
      ⟨t.val, by simpa only [LengthSelect.eq.Get_0.of.GtGet.GtLength.Gt_0.ndarray (by omega) h k.isLt X] using t.isLt⟩
  let B : Fin s[i + 1] → NDArray α (s.tail.eraseIdx i) :=
    fun k => (X.get ⟨t.val, by simpa only [Length.eq.Get_0.of.GtLength_0.ndarray (by grind) X] using t.isLt⟩).select
      ⟨i, h_tail⟩ ⟨k.val, by simp [GetTail.eq.Get_Add_1.of.GtLengthTail h_tail]⟩
  apply SEqSumSStack.of.All_SEq.Eq.Eq.ndarray (X := A) (Y := B)
    (EraseIdxTail.eq.TailEraseIdx.of.Lt_SubLength_1 (Lt_Sub.of.LtAdd h)).symm
    rfl
  intro k
  exact GetSelect.as.SelectGet.of.GtGet_0.GtGet_Add_1.LtAdd_1Length.ndarray
    (d := i) (i := k.val) (h_d := h) (h_i := k.isLt) (h_j := t.isLt) (X := X)

@[path]
private lemma ndarray
  [AddMonoid α]
-- given
  (h : s.length > i)
  (X : NDArray α s) :
-- imply
  X.sum i = ([k : s[i]] X.select ⟨i, h⟩ k).sum 0 := by
-- proof
  if h_i : s[i] = 0 then
    exact (Sum.eq.Zero.of.Eq0Get.GtLength.ndarray h h_i X).trans
      (Sum.eq.Zero.of.EqGet_0'0.GtLength_0.ndarray (s := s[i] :: s.eraseIdx i)
        (by simp) (by simp; exact h_i) _).symm
  else
    induction i generalizing s X with
    | zero =>
      cases s with
      | nil =>
        simp at h
      | cons n s =>
        rw [Sum_0.eq.Sum_Stack_Get.ndarray]
        apply congrArg (fun Y : NDArray α (n :: s) => Y.sum 0)
        apply Stack.of.All_Eq.ndarray_fin
        intro k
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
          ([k : s[i + 1]]
            (X[t]'(GtLength.of.GtLength_0.ndarray (Nat.zero_lt_of_lt h) X t)).select
              ⟨i, h_lt_length_tail⟩ ⟨k, by grind⟩).sum 0)]
      ·
        apply SEq.of.All_SEqGetS.Eq.GtLength_0.ndarray (by simp)
          (EraseIdx.eq.Cons_EraseIdxTail.of.GtLength_0 (by grind) i).symm
        intro t
        have h_t := t.isLt
        have h_get_stack := EqGetStack.of.Lt.ndarray h_t
          (fun j : Fin s[0] =>
            ([k : s[i + 1]]
              (X[j]'(GtLength.of.GtLength.ndarray h X j)).select
                ⟨i, h_lt_length_tail⟩ ⟨k, by grind⟩).sum 0)
        simp only [GetElem.getElem] at h_get_stack
        erw [h_get_stack]
        have h_len : (s.eraseIdx (i + 1)).length > 0 := by
          rw [LengthEraseIdx.eq.SubLength_1.of.GtLength (by simpa)]
          exact Gt_0.of.Gt h_i
        have h_get : t.val < (s.eraseIdx (i + 1))[0] := by
          grind
        erw [GetSumStack.eq.SumStack_Get.of.GtLength_0.ndarray h_len
          (fun k : Fin s[i + 1] => X.select ⟨i + 1, h⟩ k) ⟨t.val, h_get⟩]
        simp
        exact SEq.symm (ndarray_sum_get_select h h_lt_length_tail X t)
      ·
        intro j
        have h_j := GtLength.of.GtLength.ndarray h X j
        rw [ih (by grind) X[j] (by grind)]
        apply Eq.of.SEq
        refine SEqSumSStack.of.All_SEq.Eq.Eq.ndarray
          (X := fun k : Fin s.tail[i] => X[j].select ⟨i, h_lt_length_tail⟩ k)
          (Y := fun k : Fin s[i + 1] => X[j].select ⟨i, h_lt_length_tail⟩ ⟨k.val, by grind⟩)
          ?_ ?_ ?_
        ·
          simp
        ·
          simp [GetTail.eq.Get_Add_1.of.GtLengthTail h_lt_length_tail]
        ·
          intro t
          rfl


-- created on 2026-07-22
-- updated on 2026-12-28
