import Lemma.Tensor.Eq.is.All_EqGetS
import Lemma.Tensor.GetAppend.eq.Get.of.Lt
import Lemma.Tensor.GetAppend.eq.Get_Sub.of.GtAdd.Ge
import Lemma.Tensor.GetMap.eq.MapGet
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.MapAppend.eq.AppendMapS)
- [comm](?lemma=Tensor.AppendMapS.eq.MapAppend)
-/
@[path, comm]
private lemma main
-- given
  (A : Tensor α (n :: s))
  (B : Tensor α (m :: s))
  (f : α → β) :
-- imply
  (Tensor.vstack A B).map f = Tensor.vstack (A.map f) (B.map f) := by
-- proof
  apply Eq.of.All_EqGetS
  intro i
  if hi : (i : ℕ) < n then
    erw [GetMap.eq.MapGet (i := ⟨i, by simp [Tensor.length]⟩)]
    erw [GetAppend.eq.Get.of.Lt hi]
    erw [GetAppend.eq.Get.of.Lt hi]
    erw [GetMap.eq.MapGet (f := f) (i := ⟨i, by simp [Tensor.length]; omega⟩)]
    rfl
  else
    erw [GetMap.eq.MapGet (i := ⟨i, by simp [Tensor.length]⟩)]
    erw [GetAppend.eq.Get_Sub.of.GtAdd.Ge (by omega) i.isLt]
    erw [GetAppend.eq.Get_Sub.of.GtAdd.Ge (by omega) i.isLt]
    erw [GetMap.eq.MapGet (f := f) (i := ⟨(i : ℕ) - n, by simp [Tensor.length]; omega⟩)]
    rfl

@[path, comm]
private lemma ndarray
-- given
  (A : NDArray α (n :: s))
  (B : NDArray α (m :: s))
  (f : α → β) :
-- imply
  (NDArray.vstack A B).map f = NDArray.vstack (A.map f) (B.map f) := by
-- proof
  apply Eq.of.All_EqGetS.ndarray
  intro i
  if hi : (i : ℕ) < n then
    erw [GetMap.eq.MapGet.ndarray (i := ⟨i, by simp [NDArray.length]⟩)]
    erw [GetAppend.eq.Get.of.Lt.ndarray hi]
    erw [GetAppend.eq.Get.of.Lt.ndarray hi]
    erw [GetMap.eq.MapGet.ndarray (f := f) (i := ⟨i, by simp [NDArray.length]; omega⟩)]
    rfl
  else
    erw [GetMap.eq.MapGet.ndarray (i := ⟨i, by simp [NDArray.length]⟩)]
    erw [GetAppend.eq.Get_Sub.of.GtAdd.Ge.ndarray (by omega) i.isLt]
    erw [GetAppend.eq.Get_Sub.of.GtAdd.Ge.ndarray (by omega) i.isLt]
    erw [GetMap.eq.MapGet.ndarray (f := f) (i := ⟨(i : ℕ) - n, by simp [NDArray.length]; omega⟩)]
    rfl


-- created on 2026-08-19
-- updated on 2026-12-23
