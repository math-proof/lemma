import Lemma.Tensor.DataMul.eq.MulData
import Lemma.Tensor.Mul
import Lemma.Vector.GetMul.eq.MulGet
import Instance.Data.Tensor.Tensor
open Tensor Vector


@[path]
private lemma nat
  [Semiring α]
  [CharZero α]
-- given
  (x : Tensor α []) :
-- imply
  x * (↑(0 : ℕ) : Tensor α []) = 0 := by
-- proof
  erw [Nat.cast_zero, Tensor.Mul]
  apply MulZeroClass.mul_zero

@[path]
private lemma ndarray_nat
  [Semiring α]
  [CharZero α]
-- given
  (x : NDArray α []) :
-- imply
  x * (↑(0 : ℕ) : NDArray α []) = 0 := by
-- proof
  have hcast : (↑(0 : ℕ) : NDArray α []) = 0 := by
    apply ndarray_data_injective
    funext i
    exact Nat.cast_zero
  rw [hcast]
  apply ndarray_data_injective
  funext i
  fin_cases i
  exact mul_zero (x.data ⟨0, by simp⟩)

@[path]
private lemma main
  [MulZeroClass α]
-- given
  (X : Tensor α s) :
-- imply
  X * (0 : Tensor α []) = 0 := by
-- proof
  apply Eq.of.EqDataS
  rw [DataMul.eq.MulData.head]
  rw [EqData0'0]
  ext i
  rw [GetMul.eq.MulGet.fin]
  erw [EqGet0_0.fin]
  apply MulZeroClass.mul_zero

@[path]
private lemma ndarray
  [MulZeroClass α]
-- given
  (X : NDArray α s) :
-- imply
  X * (0 : NDArray α []) = 0 := by
-- proof
  apply ndarray_data_injective
  funext i
  exact mul_zero (X.data i)

@[path]
private lemma left
  [MulZeroClass α]
  {s : List ℕ}
-- given
  (a : α) :
-- imply
  a * (0 : Tensor α s) = 0 := by
-- proof
  apply Eq.of.EqDataS
  ext i
  simp [HMul.hMul, EqData0'0, Zero.eq.Replicate,
    List.Vector.get_replicate]
  exact MulZeroClass.mul_zero a

@[path]
private lemma ndarray_left
  [MulZeroClass α]
  {s : List ℕ}
-- given
  (a : α) :
-- imply
  a * (0 : NDArray α s) = 0 := by
-- proof
  apply ndarray_data_injective
  funext i
  exact mul_zero a

@[path]
private lemma right
  [MulZeroClass α]
  {s : List ℕ}
-- given
  (X : Tensor α s) :
-- imply
  X * (0 : α) = 0 := by
-- proof
  apply Eq.of.EqDataS
  ext i
  simp [HMul.hMul, EqData0'0, Zero.eq.Replicate,
    List.Vector.get_replicate]
  exact MulZeroClass.mul_zero (X.data.get i)

@[path]
private lemma ndarray_right
  [MulZeroClass α]
  {s : List ℕ}
-- given
  (X : NDArray α s) :
-- imply
  X * (0 : α) = 0 := by
-- proof
  apply ndarray_data_injective
  funext i
  exact mul_zero (X.data i)


-- created on 2026-09-04
-- updated on 2026-12-13
