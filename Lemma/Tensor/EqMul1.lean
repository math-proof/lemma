import Lemma.Tensor.Mul
import Instance.Data.Tensor.Tensor
open Tensor Vector


@[path]
private lemma main
  [MulOneClass α]
-- given
  (X : Tensor α []) :
-- imply
  (1 : Tensor α []) * X = X := by
-- proof
  rw [Tensor.Mul]
  apply one_mul

@[path]
private lemma ndarray
  [MulOneClass α]
-- given
  (X : NDArray α []) :
-- imply
  (1 : NDArray α []) * X = X := by
-- proof
  apply ndarray_data_injective
  funext i
  fin_cases i
  exact one_mul (X.data ⟨0, by simp⟩)

@[path]
private lemma nat
  [Semiring α]
  [CharZero α]
-- given
  (x : Tensor α []) :
-- imply
  (↑(1 : ℕ) : Tensor α []) * x = x := by
-- proof
  erw [Nat.cast_one]
  apply main

@[path]
private lemma ndarray_nat
  [Semiring α]
  [CharZero α]
-- given
  (x : NDArray α []) :
-- imply
  (↑(1 : ℕ) : NDArray α []) * x = x := by
-- proof
  have hcast : (↑(1 : ℕ) : NDArray α []) = 1 := by
    apply ndarray_data_injective
    funext i
    exact Nat.cast_one
  rw [hcast]
  apply ndarray


-- created on 2026-09-04
-- updated on 2026-12-13
