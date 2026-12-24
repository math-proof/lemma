import Lemma.Tensor.GetT.as.TGet
import Lemma.Tensor.GetUnsqueeze.as.UnsqueezeGet.of.GtGet_0.GtLength_0
import Lemma.Tensor.GetRepeat.as.RepeatGet.of.GtGet_0.GtLength_0
import Lemma.Tensor.GetSum.as.SumGet.of.GtGet_0.Gt_0.GtLength
import Lemma.List.InsertIdxAppend.eq.Append_Cons
import Lemma.Tensor.Repeat.of.Eq
import Lemma.Tensor.Sum.of.Eq
import Lemma.Tensor.Unsqueeze.of.Eq
import Lemma.Tensor.GetMul.eq.MulGetS.of.GtGet_0.GtLength_0
open Bool Fin List Nat Tensor
set_option maxHeartbeats 250000


/--
attribute generated:
- [path](?lemma=Tensor.GetBmm.eq.BmmGetS)
- [fin](?lemma=Tensor.GetBmm.eq.BmmGetS.fin)
- [comm](?lemma=Tensor.BmmGetS.eq.GetBmm)
-/
@[path, fin, comm]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (X : Tensor α (b :: bz ++ [m, k]))
  (Y : Tensor α (b :: bz ++ [k, n]))
  (i : Fin b) :
-- imply
  (X.bmm Y)[i] = X[i].bmm Y[i] := by
-- proof
  simp [GetElem.getElem]
  simp [Tensor.bmm]
  apply Eq_Cast.of.SEq.Eq (by simp [EraseIdxAppend.eq.Append_EraseIdx])
  conv_lhs => rw [Eq_Fin i]
  erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.right.fin (by grind) (by simp [EraseIdxAppend.eq.Append_EraseIdx])]
  apply SEqCast.of.SEq.Eq (by simp [EraseIdxAppend.eq.Append_EraseIdx])
  apply SEq.of.Eq
  rw [GetSum.eq.Cast_SumGet.of.GtGet_0.Gt_0.GtLength.fin (by grind) (by grind) (by grind)]
  apply Sum.of.Eq
  erw [GetMul.eq.MulGetS.of.GtGet_0.GtLength_0.fin (by grind) (by grind)]
  have h_s : (b :: bz ++ [m, k]).insertIdx ((b :: bz).length + 1) 1 = b :: bz ++ [m, 1, k] := by simp [InsertIdxAppend.eq.Append_InsertIdx]
  have := GetCast.eq.Cast_Get.of.Eq.GtLength_0.right.fin
    (s' := b :: (bz ++ [m, n, k]))
    (by grind)
    (by grind)
    ((cast (congrArg (Tensor α) h_s) (X.unsqueeze (bz.length + 1 + 1))).repeat ⟨bz.length + 1 + 1, by grind⟩ n)
    ⟨i, by grind⟩
  simp at this
  simp [this]
  conv_lhs =>
    arg 2
    erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.right.fin (by simp) (by simp)]
  have h_s₁ : (b :: bz ++ [m, k]).insertIdx ((b :: bz).length + 1) 1 = b :: bz ++ [m, 1, k] := by
    simp [InsertIdxAppend.eq.Append_InsertIdx]
  have := GetRepeat.eq.Cast_RepeatGet.of.GtGet_0.GtLength_0.fin
    (i := i)
    (by grind)
    (by simp)
    (cast (congrArg (Tensor α) h_s₁) (X.unsqueeze (bz.length + 1 + 1)))
    n
    ⟨bz.length + 1, by grind⟩
  simp at this
  simp [this]
  have h_s_t₁ : (b :: bz ++ [n, k]).insertIdx (b :: bz).length 1 = b :: bz ++ [1, n, k] := by
    simp [InsertIdxAppend.eq.Append_Cons]
  have h_s_t₂ : (b :: bz ++ [k, n]).swap ((b :: bz ++ [k, n]).length - 2) ((b :: bz ++ [k, n]).length - 1) = b :: bz ++ [n, k] := by
    simp [Swap.eq.Ite, AddAdd.eq.Add_Add, Slice.eq.Nil]
  have := GetCast.eq.Cast_Get.of.Eq.GtLength_0.right.fin
    (s' := b :: bz ++ [m, 1, k])
    (by grind)
    h_s₁
    (X.unsqueeze (bz.length + 1 + 1))
    ⟨i, by grind⟩
  simp at this
  simp [this]
  have := GetUnsqueeze.eq.Cast_UnsqueezeGet.of.GtGet_0.GtLength_0.fin (i := i) (by grind) (by grind) X (bz.length + 1)
  simp at this
  simp [this]
  apply Mul.of.Eq.left
  apply Cast.of.SEq.Eq.left (by simp)
  apply SEq.of.Eq
  erw [GetRepeat.eq.Cast_RepeatGet.of.GtGet_0.GtLength_0.fin (d := ⟨bz.length, by grind⟩) (by grind) (by grind)]
  apply Repeat.of.Eq
  erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.right.fin (s' := b :: bz ++ [1, n, k]) (by grind) (by grind)]
  apply Cast.of.SEq.Eq.left (by grind)
  apply SEq.of.Eq
  rw [GetUnsqueeze.eq.Cast_UnsqueezeGet.of.GtGet_0.GtLength_0.fin (by grind) (by grind)]
  simp [GetCast.eq.Cast_Get.of.Eq.GtLength_0.right.fin (by grind) h_s_t₂]
  apply Unsqueeze.of.Eq
  apply Cast.of.SEq.Eq.left
  exact congrArg List.tail h_s_t₂
  apply GetT.as.TGet

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (X : NDArray α (b :: bz ++ [m, k]))
  (Y : NDArray α (b :: bz ++ [k, n]))
  (i : Fin b) :
-- imply
  (X.bmm Y)[i] = X[i].bmm Y[i] := by
-- proof
  simp [GetElem.getElem]
  change (X.bmm Y)[i] = X[i].bmm Y[i]
  simp only [NDArray.bmm]
  apply Eq_Cast.of.SEq.Eq (by simp [EraseIdxAppend.eq.Append_EraseIdx])
  erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.ndarray_right (by grind) (by simp [EraseIdxAppend.eq.Append_EraseIdx])]
  apply SEqCast.of.SEq.Eq (by simp [EraseIdxAppend.eq.Append_EraseIdx])
  apply SEq.of.Eq
  erw [GetSum.eq.Cast_SumGet.of.GtGet_0.Gt_0.GtLength.ndarray (by grind) (by grind) (by grind)]
  apply Sum.of.Eq.ndarray
  erw [GetMul.eq.MulGetS.of.GtGet_0.GtLength_0.ndarray (by grind) (by grind)]
  simp only [GetElem.getElem]
  have h_s : (b :: bz ++ [m, k]).insertIdx ((b :: bz).length + 1) 1 = b :: bz ++ [m, 1, k] := by simp [InsertIdxAppend.eq.Append_InsertIdx]
  have := GetCast.eq.Cast_Get.of.Eq.GtLength_0.ndarray_right
    (s' := b :: (bz ++ [m, n, k]))
    (by grind)
    (by grind)
    ((cast (congrArg (NDArray α) h_s) (X.unsqueeze (bz.length + 1 + 1))).repeat ⟨bz.length + 1 + 1, by grind⟩ n)
    ⟨i, by grind⟩
  simp at this
  simp only [GetElem.getElem] at this
  erw [this]
  have h_s₁ : (b :: bz ++ [m, k]).insertIdx ((b :: bz).length + 1) 1 = b :: bz ++ [m, 1, k] := by
    simp [InsertIdxAppend.eq.Append_InsertIdx]
  have := GetRepeat.eq.Cast_RepeatGet.of.GtGet_0.GtLength_0.ndarray
    (i := i)
    (by grind)
    (by simp)
    (cast (congrArg (NDArray α) h_s₁) (X.unsqueeze (bz.length + 1 + 1)))
    n
    ⟨bz.length + 1, by grind⟩
  simp at this
  simp only [GetElem.getElem] at this
  erw [this]
  have h_s_t₁ : (b :: bz ++ [n, k]).insertIdx (b :: bz).length 1 = b :: bz ++ [1, n, k] := by
    simp [InsertIdxAppend.eq.Append_Cons]
  have h_s_t₂ : (b :: bz ++ [k, n]).swap ((b :: bz ++ [k, n]).length - 2) ((b :: bz ++ [k, n]).length - 1) = b :: bz ++ [n, k] := by
    simp [Swap.eq.Ite, AddAdd.eq.Add_Add, Slice.eq.Nil]
  have := GetCast.eq.Cast_Get.of.Eq.GtLength_0.ndarray_right
    (s' := b :: bz ++ [m, 1, k])
    (by grind)
    h_s₁
    (X.unsqueeze (bz.length + 1 + 1))
    ⟨i, by grind⟩
  simp at this
  simp only [GetElem.getElem] at this
  erw [this]
  have := GetUnsqueeze.eq.Cast_UnsqueezeGet.of.GtGet_0.GtLength_0.ndarray (i := i) (by grind) (by grind) X (bz.length + 1)
  simp at this
  simp only [GetElem.getElem] at this
  erw [this]
  apply Mul.of.Eq.left
  apply Eq.trans (GetCast.eq.Cast_Get.of.Eq.GtLength_0.ndarray_right
    (s' := b :: bz ++ [m, n, k]) (by grind) (by grind) _ _)
  apply Cast.of.SEq.Eq.left (by simp)
  apply SEq.of.Eq
  erw [GetRepeat.eq.Cast_RepeatGet.of.GtGet_0.GtLength_0.ndarray (d := ⟨bz.length, by grind⟩) (by grind) (by grind)]
  apply Repeat.of.Eq.ndarray
  erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.ndarray_right (s' := b :: bz ++ [1, n, k]) (by grind) (by grind)]
  apply Cast.of.SEq.Eq.left (by grind)
  apply SEq.of.Eq
  erw [GetUnsqueeze.eq.Cast_UnsqueezeGet.of.GtGet_0.GtLength_0.ndarray (by grind) (by grind)]
  apply Unsqueeze.of.Eq.ndarray
  erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.ndarray_right (s' := b :: bz ++ [n, k]) (by grind) h_s_t₂]
  apply Cast.of.SEq.Eq.left
  exact congrArg List.tail h_s_t₂
  apply GetT.as.TGet.ndarray


-- created on 2026-06-24
-- updated on 2026-12-24
