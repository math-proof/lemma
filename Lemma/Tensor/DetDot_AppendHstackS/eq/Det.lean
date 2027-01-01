import Lemma.Tensor.DetAppendHstackS.eq.MulDetS
import Lemma.Tensor.EqMul1
import Lemma.Tensor.ToMatrixDot.eq.MulToMatrixS
import Lemma.Tensor.ToMatrixEye.eq.One
import Def.Tensor.Tensor.Nat
open Tensor


@[path]
private lemma main
  [CommRing α] [CharZero α]
-- given
  (A : Tensor α [n + n, n + n])
  (B : Tensor α [n, n]) :
-- imply
  (A ⬝ᵥ Tensor.vstack ((Tensor.eye n).hstack B) ((0 : Tensor α [n, n]).hstack (Tensor.eye n))).det = A.det := by
-- proof
  let I : Tensor α [n, n] := Tensor.eye n
  let P := Tensor.vstack (I.hstack B) ((0 : Tensor α [n, n]).hstack I)
  apply Eq.trans (Det.eq.DetToMatrix (A ⬝ᵥ P))
  rw [ToMatrixDot.eq.MulToMatrixS, Matrix.det_mul]
  have hI : I.toMatrix.det = 1 := by
    rw [ToMatrixEye.eq.One, Matrix.det_one]
  have hP : P.toMatrix.det = 1 := by
    have h := DetAppendHstackS.eq.MulDetS.triu I I B
    rw [Det.eq.DetToMatrix P, Det.eq.DetToMatrix I] at h
    simp only [id] at h
    rw [h, hI]
    exact EqMul1 (1 : Tensor α [])
  rw [hP, mul_one]
  exact (Det.eq.DetToMatrix A).symm

@[path]
private lemma ndarray
  [CommRing α] [CharZero α]
-- given
  (A : NDArray α [n + n, n + n])
  (B : NDArray α [n, n]) :
-- imply
  (A ⬝ᵥ NDArray.vstack ((NDArray.eye n).hstack B) ((0 : NDArray α [n, n]).hstack (NDArray.eye n))).det = A.det := by
-- proof
  let I : NDArray α [n, n] := NDArray.eye n
  let P := NDArray.vstack (I.hstack B) ((0 : NDArray α [n, n]).hstack I)
  apply Eq.trans (Det.eq.DetToMatrix.ndarray (A ⬝ᵥ P))
  rw [ToMatrixDot.eq.MulToMatrixS.ndarray, Matrix.det_mul]
  have hI : I.toMatrix.det = 1 := by
    rw [ToMatrixEye.eq.One.ndarray, Matrix.det_one]
  have hP : P.toMatrix.det = 1 := by
    have h := DetAppendHstackS.eq.MulDetS.ndarray_triu I I B
    rw [Det.eq.DetToMatrix.ndarray P, Det.eq.DetToMatrix.ndarray I] at h
    simp only [id] at h
    rw [h, hI]
    exact EqMul1.ndarray (1 : NDArray α [])
  rw [hP, mul_one]
  exact (Det.eq.DetToMatrix.ndarray A).symm


-- created on 2020-08-18
-- updated on 2026-12-29
