import Lemma.Tensor.EqLengthStack
import Lemma.Tensor.Eq.is.All_EqGetS
import Lemma.Tensor.EqGetStack
import Lemma.Tensor.GetAppend.eq.Get.of.Lt
import Lemma.Tensor.GetAppend.eq.Get_Sub.of.GtAdd.Ge
open Tensor


@[path]
private lemma main
  {n : ℕ}
-- given
  (f : ℕ → Tensor α s) :
-- imply
  [i < n + j] f i = Tensor.vstack ([i < n] f i) ([i < j] f (n + i)) := by
-- proof
  have h_length := EqLengthStack f (n + j)
  apply Eq.of.All_EqGetS
  intro i
  rw [EqGetStack.fun]
  if h : i < n then
    simp
    erw [GetAppend.eq.Get.of.Lt h]
    simp [GetElem.getElem]
    erw [EqGetStack.fun.fin]
  else
    simp at h ⊢
    erw [GetAppend.eq.Get_Sub.of.GtAdd.Ge (by simp_all) (by simp_all)]
    simp [GetElem.getElem]
    erw [EqGetStack.fin]
    grind


-- created on 2019-10-14
-- updated on 2025-06-14
