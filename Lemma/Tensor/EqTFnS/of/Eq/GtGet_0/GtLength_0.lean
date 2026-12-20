import Lemma.Tensor.EqTFnS.of.Eq.GtLength
open Tensor


@[path]
private lemma main
  {A : Tensor α s}
  {B : Tensor α s'}
  {g : List ℕ → List ℕ}
-- given
  (h_s : s.length > 0)
  (h_i : i < s[0])
  (h : A ≃ B)
  (f : (s : List ℕ) → (X : Tensor α s) → (i : Fin X.length) → Tensor α (g s)) :
-- imply
  have h_i : i < A.length := by rwa [Length.eq.Get_0.of.GtLength_0 h_s]
  f s A ⟨i, h_i⟩ ≃ f s' B ⟨i, by rwa [← Length.of.SEq h]⟩ := by
-- proof
  intro h_i
  apply EqTFnS.of.Eq.GtLength.tensor h_i h

@[path]
private lemma ndarray
  {A : NDArray α s}
  {B : NDArray α s'}
  {g : List ℕ → List ℕ}
-- given
  (h_s : s.length > 0)
  (h_i : i < s[0])
  (h : A ≃ B)
  (f : (s : List ℕ) → (X : NDArray α s) → (i : Fin X.length) → NDArray α (g s)) :
-- imply
  have h_i : i < A.length := by rwa [Length.eq.Get_0.of.GtLength_0.ndarray h_s]
  f s A ⟨i, h_i⟩ ≃ f s' B ⟨i, by rwa [← Length.of.SEq.ndarray h]⟩ := by
-- proof
  intro h_i
  apply EqTFnS.of.Eq.GtLength.ndarray_tensor h_i h


-- created on 2025-07-13
-- updated on 2026-12-20
