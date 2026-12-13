import Lemma.Tensor.SEqArraySliceSData.of.Eq
open Tensor


@[path]
private lemma main
  {A : Tensor α s}
  {B : Tensor α s'}
-- given
  (h : A ≃ B)
  (h₀ : i = i')
  (h₁ : n = n') :
-- imply
  A.data.array_slice i n ≃ B.data.array_slice i' n' := by
-- proof
  rw [h₀]
  rw [h₁]
  apply SEqArraySliceSData.of.Eq h

@[path]
private lemma ndarray
  {A : NDArray α s}
  {B : NDArray α s'}
-- given
  (h : Function.SEq A.data B.data)
  (h₀ : i = i')
  (h₁ : n = n') :
-- imply
  Function.SEq (Function.array_slice A.data i n) (Function.array_slice B.data i' n') := by
-- proof
  rw [h₀]
  rw [h₁]
  apply SEqArraySliceSData.of.Eq.ndarray h


-- created on 2025-06-29
-- updated on 2026-12-14
