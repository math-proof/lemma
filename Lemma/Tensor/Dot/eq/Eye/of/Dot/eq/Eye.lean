import Lemma.Tensor.Eq.is.ToMatrix
import Lemma.Tensor.ToMatrixDot.eq.MulToMatrixS
import Lemma.Tensor.ToMatrixEye.eq.One
import Def.Tensor.Tensor.Nat
open Tensor


@[path]
private lemma main
  [CommSemiring α] [CharZero α]
  {A B : Tensor α [n, n]}
-- given
  (h : A ⬝ᵥ B = Tensor.eye (α := α) n) :
-- imply
  B ⬝ᵥ A = Tensor.eye (α := α) n := by
-- proof
  apply Eq.of.ToMatrix
  apply Eq.trans (ToMatrixDot.eq.MulToMatrixS B A)
  apply Eq.trans _ (ToMatrixEye.eq.One (α := α)).symm
  apply (mul_eq_one_comm (a := A.toMatrix) (b := B.toMatrix)).mp
  apply Eq.trans (ToMatrixDot.eq.MulToMatrixS A B).symm
  apply Eq.trans (congrArg toMatrix h)
  apply ToMatrixEye.eq.One

@[path]
private lemma ndarray
  [CommSemiring α] [CharZero α]
  {A B : NDArray α [n, n]}
-- given
  (h : A ⬝ᵥ B = NDArray.eye (α := α) n) :
-- imply
  B ⬝ᵥ A = NDArray.eye (α := α) n := by
-- proof
  apply Eq.of.ToMatrix.ndarray
  apply Eq.trans (ToMatrixDot.eq.MulToMatrixS.ndarray B A)
  apply Eq.trans _ (ToMatrixEye.eq.One.ndarray (α := α)).symm
  apply (mul_eq_one_comm (a := A.toMatrix) (b := B.toMatrix)).mp
  apply Eq.trans (ToMatrixDot.eq.MulToMatrixS.ndarray A B).symm
  apply Eq.trans (congrArg NDArray.toMatrix h)
  apply ToMatrixEye.eq.One.ndarray


-- created on 2026-09-05
-- updated on 2026-12-29
