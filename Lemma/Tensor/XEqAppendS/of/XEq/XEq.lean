import Lemma.Tensor.GetAppend.eq.Get.of.Lt
import Lemma.Tensor.GetAppend.eq.Get_Sub.of.GtAdd.Ge
import Lemma.Tensor.XEq.is.All_XEqGetS
open Tensor


@[path]
private lemma main
  [XEq α]
  {A A' : Tensor α (n :: s)}
  {B B' : Tensor α (m :: s)}
-- given
  (h_A : A ≈ A')
  (h_B : B ≈ B') :
-- imply
  Tensor.vstack A B ≈ Tensor.vstack A' B' := by
-- proof
  apply XEq.of.All_XEqGetS
  intro i
  if hi : (i : ℕ) < n then
    erw [GetAppend.eq.Get.of.Lt hi]
    erw [GetAppend.eq.Get.of.Lt hi]
    apply All_XEqGetS.of.XEq h_A ⟨i, hi⟩
  else
    erw [GetAppend.eq.Get_Sub.of.GtAdd.Ge (by grind) (by grind)]
    erw [GetAppend.eq.Get_Sub.of.GtAdd.Ge (by grind) (by grind)]
    apply All_XEqGetS.of.XEq h_B ⟨(i : ℕ) - n, by grind⟩

@[path]
private lemma ndarray
  [XEq α]
  {A A' : NDArray α (n :: s)}
  {B B' : NDArray α (m :: s)}
-- given
  (h_A : A ≈ A')
  (h_B : B ≈ B') :
-- imply
  NDArray.vstack A B ≈ NDArray.vstack A' B' := by
-- proof
  apply XEq.of.All_XEqGetS.ndarray
  intro i
  if hi : (i : ℕ) < n then
    erw [GetAppend.eq.Get.of.Lt.ndarray hi]
    erw [GetAppend.eq.Get.of.Lt.ndarray hi]
    apply All_XEqGetS.of.XEq.ndarray h_A ⟨i, hi⟩
  else
    erw [GetAppend.eq.Get_Sub.of.GtAdd.Ge.ndarray (by grind) (by grind)]
    erw [GetAppend.eq.Get_Sub.of.GtAdd.Ge.ndarray (by grind) (by grind)]
    apply All_XEqGetS.of.XEq.ndarray h_B ⟨(i : ℕ) - n, by grind⟩


-- created on 2026-08-19
-- updated on 2026-12-24
