import Def.Data.Tensor.Tensor
import Lemma.Tensor.GtLength.of.Eq
open Tensor


@[path]
private lemma main
  {A : Tensor α s}
  {B : Tensor α s'}
-- given
  (h : A ≃ B) :
-- imply
  ∀ i : Fin A.length, A.get i ≃ B.get ⟨i, GtLength.of.Eq h i⟩ := by
-- proof
  let ⟨h_s, h⟩ := h
  intro i
  subst h_s
  have := HEq.eq h
  aesop

@[path]
private lemma ndarray
  {A : NDArray α s}
  {B : NDArray α s'}
-- given
  (h : A ≃ B) :
-- imply
  ∀ i : Fin A.length, A.get i ≃ B.get ⟨i, GtLength.of.Eq.ndarray h i⟩ := by
-- proof
  let ⟨h_s, h⟩ := h
  intro i
  subst h_s
  have := HEq.eq h
  aesop


-- created on 2025-07-24
-- updated on 2026-12-12
