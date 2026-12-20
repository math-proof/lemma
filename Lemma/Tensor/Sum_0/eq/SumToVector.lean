import Lemma.Fin.Sum.of.All_Eq
import Lemma.Tensor.GetToVector.eq.Get
import Lemma.Tensor.Sum_0.eq.Sum_Get
open Fin Tensor Vector


@[path]
private lemma main
  [AddCommMonoid α]
-- given
  (X : Tensor α (n :: s)) :
-- imply
  X.sum 0 = X.toVector.sum := by
-- proof
  rw [Sum.eq.Sum_Get]
  simp [GetElem.getElem]
  have h_all := GetToVector.eq.Get.cons.fin X
  erw [Sum.of.All_Eq h_all]
  rw [Sum_0.eq.Sum_Get.fin]

@[path]
private lemma ndarray
  [AddCommMonoid α]
-- given
  (X : NDArray α (n :: s)) :
-- imply
  X.sum 0 = X.toVector.sum := by
-- proof
  rw [Sum.eq.Sum_Get.fun]
  simp [GetElem.getElem]
  have h_all := GetToVector.eq.Get.ndarray_cons X
  erw [Sum.of.All_Eq h_all]
  rw [Sum_0.eq.Sum_Get.ndarray]


-- created on 2025-11-01
-- updated on 2026-12-20
