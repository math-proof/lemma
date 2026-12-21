import Lemma.Vector.Sum.All_Eq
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
  have h_all := GetToVector.eq.Get.cons.fin X
  refine' (Sum_0.eq.Sum_Get X).trans _
  rw [Sum.eq.Sum_Get]
  apply Sum.All_Eq
  intro i
  exact (h_all i).symm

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
  have h_cong : ∑ i : Fin n, X.toVector[i] = ∑ i : Fin n, X[i] := by
    apply Sum.All_Eq
    intro i
    exact h_all i
  erw [h_cong]
  rw [Sum_0.eq.Sum_Get.ndarray]


-- created on 2025-11-01
-- updated on 2026-12-21
