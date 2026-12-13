import Lemma.Tensor.DataMul.eq.MulData
import Lemma.Vector.GetMul.eq.MulGet
import Lemma.Tensor.Mul
import Instance.Data.Tensor.Tensor
open Tensor Vector


@[path]
private lemma nat
  [Semiring α]
  [CharZero α]
-- given
  (x : Tensor α []) :
-- imply
  x * (↑(1 : ℕ) : Tensor α []) = x := by
-- proof
  erw [Nat.cast_one, Tensor.Mul]
  apply mul_one

@[path]
private lemma ndarray_nat
  [Semiring α]
  [CharZero α]
-- given
  (x : NDArray α []) :
-- imply
  x * (↑(1 : ℕ) : NDArray α []) = x := by
-- proof
  have hcast : (↑(1 : ℕ) : NDArray α []) = 1 := by
    apply ndarray_data_injective
    funext i
    exact Nat.cast_one
  rw [hcast]
  apply ndarray_data_injective
  funext i
  fin_cases i
  exact mul_one (x.data ⟨0, by simp⟩)

@[path]
private lemma main
  [MulOneClass α]
-- given
  (X : Tensor α s) :
-- imply
  X * (1 : Tensor α []) = X := by
-- proof
  apply Eq.of.EqDataS
  rw [DataMul.eq.MulData.head]
  ext i
  rw [GetMul.eq.MulGet.fin]
  apply mul_one

@[path]
private lemma ndarray
  [MulOneClass α]
-- given
  (X : NDArray α s) :
-- imply
  X * (1 : NDArray α []) = X := by
-- proof
  apply ndarray_data_injective
  funext i
  exact mul_one (X.data i)


-- created on 2026-09-04
-- updated on 2026-12-13
