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
    have h_get : ([i < j] f (n + (i : ℕ))).get ⟨(i : ℕ) - n, by simp [Tensor.length]; omega⟩ = f (n + ((i : ℕ) - n)) := by
      simpa [Tensor.length] using EqGetStack.fun.fin (f := fun t : ℕ => f (n + t)) ⟨(i : ℕ) - n, by omega⟩
    erw [h_get]
    congr 1
    omega

@[path]
private lemma ndarray
  {n : ℕ}
-- given
  (f : ℕ → NDArray α s) :
-- imply
  [i : n + j] f i = NDArray.vstack ([i : n] f i) ([i : j] f (n + i)) := by
-- proof
  have h_length := EqLengthStack.ndarray f (n + j)
  apply Eq.of.All_EqGetS.ndarray
  intro i
  rw [EqGetStack.ndarray_fun]
  if h : i < n then
    simp
    erw [GetAppend.eq.Get.of.Lt.ndarray h]
    simp [GetElem.getElem]
    change f ↑i = ([i : n] f ↑i)[(⟨↑i, h⟩ : Fin n)]
    exact (EqGetStack.ndarray_fun (f := f) (i := (⟨↑i, h⟩ : Fin n))).symm
  else
    simp at h ⊢
    erw [GetAppend.eq.Get_Sub.of.GtAdd.Ge.ndarray (by simp_all) (by simp_all)]
    simp [GetElem.getElem]
    change f ↑i = ([i : j] f (n + (i : ℕ)))[(⟨(i : ℕ) - n, by omega⟩ : Fin j)]
    have h_get := EqGetStack.ndarray_fun (f := fun t : ℕ => f (n + t)) (i := (⟨(i : ℕ) - n, by omega⟩ : Fin j))
    refine (congrArg f ?_).trans h_get.symm
    simp
    omega


-- created on 2019-10-14
-- updated on 2026-12-24
