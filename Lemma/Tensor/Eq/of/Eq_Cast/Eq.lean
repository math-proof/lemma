import Instance.Data.Tensor.Tensor
import Lemma.Bool.SEq.is.Eq
import Lemma.Bool.SEqCast.of.Eq
import Lemma.Bool.SEq.of.SEq.SEq
open Bool


@[path]
private lemma main
  {X : Tensor α s}
  {Y : Tensor α s'}
-- given
  (h₀ : s = s')
  (h₁ : Y = cast (by rw [h₀]) X) :
-- imply
  Y ≃ X := by
-- proof
  let X' : Tensor α s' := cast (by rw [h₀]) X
  have h_X : X' = cast (by rw [h₀]) X := rfl
  rw [← h_X] at h₁
  apply SEq.of.SEq.SEq (SEq.of.Eq h₁)
  apply SEq.symm
  apply SEqCast.of.Eq h₀ X

@[path]
private lemma ndarray
  {X : NDArray α s}
  {Y : NDArray α s'}
-- given
  (h₀ : s = s')
  (h₁ : Y = cast (by rw [h₀]) X) :
-- imply
  Y ≃ X := by
-- proof
  let X' : NDArray α s' := cast (by rw [h₀]) X
  have h_X : X' = cast (by rw [h₀]) X := rfl
  rw [← h_X] at h₁
  apply SEq.of.SEq.SEq (SEq.of.Eq h₁)
  apply SEq.symm
  apply SEqCast.of.Eq h₀ X


-- created on 2025-06-29
-- updated on 2026-11-30
