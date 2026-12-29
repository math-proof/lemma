import Lemma.Tensor.Det.eq.DetToMatrix
import Lemma.Tensor.ToMatrixDot.eq.MulToMatrixS
open Tensor


@[path]
private lemma main
  [CommRing α]
-- given
  (A B : Tensor α [n, n]) :
-- imply
  (A ⬝ᵥ B).det = A.det * B.det := by
-- proof
  apply Eq.trans (congrArg (id (α := Tensor α [])) (Det.eq.DetToMatrix (A ⬝ᵥ B)))
  rw [ToMatrixDot.eq.MulToMatrixS, Matrix.det_mul]
  rw [← Det.eq.DetToMatrix A, ← Det.eq.DetToMatrix B]
  rfl

@[path]
private lemma ndarray
  [CommRing α]
-- given
  (A B : NDArray α [n, n]) :
-- imply
  (A ⬝ᵥ B).det = A.det * B.det := by
-- proof
  apply Eq.trans (congrArg (id (α := NDArray α [])) (Det.eq.DetToMatrix.ndarray (A ⬝ᵥ B)))
  rw [ToMatrixDot.eq.MulToMatrixS.ndarray, Matrix.det_mul]
  rw [← Det.eq.DetToMatrix.ndarray A, ← Det.eq.DetToMatrix.ndarray B]
  rfl

@[path]
private lemma trois
  [CommRing α]
-- given
  (A B C : Tensor α [n, n]) :
-- imply
  ((A ⬝ᵥ B : Tensor α [n, n]) ⬝ᵥ C).det = A.det * B.det * C.det :=
-- proof
  (main (A ⬝ᵥ B) C).trans (congrArg (· * C.det) (main A B))

@[path]
private lemma ndarray_trois
  [CommRing α]
-- given
  (A B C : NDArray α [n, n]) :
-- imply
  ((A ⬝ᵥ B : NDArray α [n, n]) ⬝ᵥ C).det = A.det * B.det * C.det :=
-- proof
  (ndarray (A ⬝ᵥ B) C).trans (congrArg (· * C.det) (ndarray A B))


-- created on 2020-08-20
-- updated on 2026-09-07
-- updated on 2026-09-27
-- updated on 2026-12-29
