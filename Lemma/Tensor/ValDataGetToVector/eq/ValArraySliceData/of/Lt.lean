import Lemma.Tensor.ValDataGetToVector.eq.ValArraySliceData
open Tensor


@[path]
private lemma main
-- given
  (h : i < s₀)
  (X : Tensor α (s₀ :: s)) :
-- imply
  X.toVector[i].data.val = (X.data.array_slice (i * s.prod) s.prod).val := by
-- proof
  erw [ValDataGetToVector.eq.ValArraySliceData X ⟨i, h⟩]

@[path]
private lemma ndarray
-- given
  (h : i < s₀)
  (X : NDArray α (s₀ :: s)) :
-- imply
  Function.SEq (X.toVector ⟨i, h⟩).data
    (Function.array_slice X.data (i * s.prod) s.prod) :=
-- proof
  ValDataGetToVector.eq.ValArraySliceData.ndarray X ⟨i, h⟩


-- created on 2025-06-29
-- updated on 2026-12-14
