import Lemma.Tensor.Length.of.SEq
open Tensor


@[path]
private lemma main
  {A : Tensor α s}
  {B : Tensor α s'}
  {g : (s : List ℕ) → Fin s.length → List ℕ}
-- given
  (h_i : s.length > i)
  (h : A ≃ B)
  (f : (s : List ℕ) → (i : Fin s.length) → Tensor α s → Tensor α (g s i)) :
-- imply
  f s ⟨i, h_i⟩ A ≃ f s' ⟨i, by rwa [← h.left]⟩ B := by
-- proof
  simp [SEq] at h ⊢
  let ⟨h_s, h⟩ := h
  cases A
  cases B
  constructor
  ·
    simp_all
    congr
    simp_all
  ·
    congr
    aesop

@[path]
private lemma tensor
  {A : Tensor α s}
  {B : Tensor α s'}
  {g : List ℕ → List ℕ}
-- given
  (h_i : A.length > i)
  (h : A ≃ B)
  (f : (s : List ℕ) → (X : Tensor α s) → (i : Fin X.length) → Tensor α (g s)) :
-- imply
  f s A ⟨i, h_i⟩ ≃ f s' B ⟨i, by rwa [← Length.of.SEq h]⟩ := by
-- proof
  simp [SEq] at h ⊢
  let ⟨h_s, h⟩ := h
  cases A
  cases B
  constructor
  ·
    simp_all
  ·
    congr
    aesop

@[path]
private lemma ndarray
  {A : NDArray α s}
  {B : NDArray α s'}
  {g : (s : List ℕ) → Fin s.length → List ℕ}
-- given
  (h_i : s.length > i)
  (h : A ≃ B)
  (f : (s : List ℕ) → (i : Fin s.length) → NDArray α s → NDArray α (g s i)) :
-- imply
  f s ⟨i, h_i⟩ A ≃ f s' ⟨i, by rwa [← h.left]⟩ B := by
-- proof
  simp [SEq] at h ⊢
  let ⟨h_s, h⟩ := h
  cases A
  cases B
  constructor
  ·
    simp_all
    congr
    simp_all
  ·
    congr
    aesop

@[path]
private lemma ndarray_tensor
  {A : NDArray α s}
  {B : NDArray α s'}
  {g : List ℕ → List ℕ}
-- given
  (h_i : A.length > i)
  (h : A ≃ B)
  (f : (s : List ℕ) → (X : NDArray α s) → (i : Fin X.length) → NDArray α (g s)) :
-- imply
  f s A ⟨i, h_i⟩ ≃ f s' B ⟨i, by rwa [← Length.of.SEq.ndarray h]⟩ := by
-- proof
  simp [SEq] at h ⊢
  let ⟨h_s, h⟩ := h
  cases A
  cases B
  constructor
  ·
    simp_all
  ·
    congr
    aesop


-- created on 2025-07-13
-- updated on 2026-12-15
