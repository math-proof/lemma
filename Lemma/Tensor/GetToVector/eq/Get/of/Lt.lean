import Lemma.Tensor.GetToVector.eq.Get
open Tensor


@[path]
private lemma main
  {X : Tensor α (n :: s)}
-- given
  (h : X.length > i) :
-- imply
  X.toVector[i] = X[i] := by
-- proof
  simp [Tensor.length] at h
  let i : Fin n := ⟨i, h⟩
  have := GetToVector.eq.Get.cons X i
  simp_all
  assumption

@[path]
private lemma ndarray
  {X : NDArray α (n :: s)}
-- given
  (h : X.length > i) :
-- imply
  X.toVector[i] = X[i] := by
-- proof
  simp only [NDArray.length, List.length_cons, gt_iff_lt] at h
  exact GetToVector.eq.Get.ndarray_cons X ⟨i, h⟩


-- created on 2025-05-27
-- updated on 2026-12-17
