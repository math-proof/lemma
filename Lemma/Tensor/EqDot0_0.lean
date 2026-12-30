import Lemma.Tensor.Eq.is.ToMatrix
import Lemma.Tensor.EqToMatrix0'0
import Lemma.Tensor.ToMatrixDot.eq.MulToMatrixS
open Tensor


@[path]
private lemma main
  [NonUnitalNonAssocSemiring α]
-- given
  (A : Tensor α [l, n]) :
-- imply
  (0 : Tensor α [m, l]) ⬝ᵥ A = (0 : Tensor α [m, n]) := by
-- proof
  apply Eq.of.ToMatrix
  apply Eq.trans (ToMatrixDot.eq.MulToMatrixS (0 : Tensor α [m, l]) A)
  apply Eq.trans (congrArg (fun M => HMul.hMul M A.toMatrix) EqToMatrix0'0)
  apply Eq.trans (Matrix.zero_mul A.toMatrix)
  exact EqToMatrix0'0.symm

@[path]
private lemma ndarray
  [NonUnitalNonAssocSemiring α]
-- given
  (A : NDArray α [l, n]) :
-- imply
  (0 : NDArray α [m, l]) ⬝ᵥ A = (0 : NDArray α [m, n]) := by
-- proof
  apply Eq.of.ToMatrix.ndarray
  apply Eq.trans (ToMatrixDot.eq.MulToMatrixS.ndarray (0 : NDArray α [m, l]) A)
  apply Eq.trans (congrArg (fun M => HMul.hMul M A.toMatrix) EqToMatrix0'0.ndarray)
  apply Eq.trans (Matrix.zero_mul A.toMatrix)
  exact EqToMatrix0'0.ndarray.symm


-- created on 2026-09-07
-- updated on 2026-12-30
