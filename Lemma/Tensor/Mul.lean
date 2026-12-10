import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Vector.Map₂.eq.Map.of.Eq_1
import Instance.Data.Tensor.Defs.Part2
open Tensor Vector


@[path]
private lemma main
  [Mul α]
-- given
  (X Y : Tensor α []) :
-- imply
  X * Y = Mul.mul X Y := by
-- proof
  apply Eq.of.EqDataS
  simp [HMul.hMul, Mul.mul]
  erw [Map₂.eq.Map.of.Eq_1 (n := [].prod) (by rfl)]
  rfl

@[path]
private lemma ndarray
  [Mul α]
-- given
  (X Y : NDArray α []) :
-- imply
  X * Y = Mul.mul X Y := by
-- proof
  simp only [HMul.hMul, Mul.mul, NDArray.mk.injEq]
  funext i
  congr 2
  apply Fin.ext
  have hi : i.val < 1 := by
    have := i.isLt
    simpa [List.prod] using this
  change (0 : ℕ) = i.val
  omega

@[path]
private lemma Comm
  [CommMagma α]
-- given
  (X Y : Tensor α []) :
-- imply
  Mul.mul X Y = Mul.mul Y X := by
-- proof
  apply Eq.of.EqDataS
  ext i
  simp [Mul.mul]
  erw [GetMul.eq.MulGetS.fin (a := X.data) (b := Y.data) (i := i)]
  erw [GetMul.eq.MulGetS.fin (a := Y.data) (b := X.data) (i := i)]
  rw [_root_.mul_comm]

@[path]
private lemma ndarray_Comm
  [CommMagma α]
-- given
  (X Y : NDArray α []) :
-- imply
  Mul.mul X Y = Mul.mul Y X := by
-- proof
  simp only [Mul.mul, NDArray.mk.injEq]
  funext i
  exact _root_.mul_comm (X.data i) (Y.data i)

@[path]
private lemma hComm
-- given
  (X Y : Tensor ℝ []) :
-- imply
  X * Y = Y * X := by
-- proof
  rw [main, main (X := Y) (Y := X)]
  apply Comm

@[path]
private lemma ndarray_hComm
-- given
  (X Y : NDArray ℝ []) :
-- imply
  X * Y = Y * X := by
-- proof
  rw [ndarray, ndarray (X := Y) (Y := X)]
  apply ndarray_Comm

@[path, comm]
private lemma nat
  [Semiring α]
  [CharZero α]
-- given
  (x : Tensor α [])
  (n : ℕ) :
-- imply
  x * (n : Tensor α []) = (n : Tensor α []) * x := by
-- proof
  repeat rw [main]
  apply Eq.of.EqDataS
  ext i
  simp only [Mul.mul]
  repeat rw [GetMul.eq.MulGetS.fin]
  have hn : (n : Tensor α []).data.get i = (n : α) := by
    fin_cases i
    rfl
  rw [hn]
  exact (Nat.cast_commute n _).symm.eq

@[path, comm]
private lemma ndarray_nat
  [Semiring α]
  [CharZero α]
-- given
  (x : NDArray α [])
  (n : ℕ) :
-- imply
  x * (n : NDArray α []) = (n : NDArray α []) * x := by
-- proof
  rw [ndarray, ndarray (X := (n : NDArray α [])) (Y := x)]
  simp only [Mul.mul, NDArray.mk.injEq]
  funext i
  exact (Nat.cast_commute n (x.data i)).symm.eq


-- created on 2026-09-02
-- updated on 2026-12-11
