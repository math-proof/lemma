import Lemma.Tensor.Det.eq.DetToMatrix
import Lemma.Tensor.ToMatrixDot.eq.MulToMatrixS
import Lemma.Tensor.ToMatrixEye.eq.One
import Lemma.Tensor.ToMatrixT.eq.TToMatrix
import Syntax.Term.Pow_Prod
import Def.Tensor.Tensor.Nat
open Tensor


@[path]
private lemma main
  [CommRing α] [CharZero α]
  {X : Tensor α [n, n]}
-- given
  (h : Xᵀ ⬝ᵥ X = Tensor.eye (α := α) n) :
-- imply
  X.det² = 1 := by
-- proof
  let XT : Tensor α [n, n] := Xᵀ
  have h' : XT ⬝ᵥ X = Tensor.eye (α := α) n := h
  have hm : (XT ⬝ᵥ X).toMatrix = (Tensor.eye (α := α) n).toMatrix :=
    congrArg Tensor.toMatrix h'
  rw [ToMatrixDot.eq.MulToMatrixS, ToMatrixT.eq.TToMatrix, ToMatrixEye.eq.One] at hm
  have hd : (X.toMatrix.transpose * X.toMatrix).det = (1 : Tensor α [] ^ (n × n)).det :=
    congrArg Matrix.det hm
  rw [Matrix.det_mul, Matrix.det_transpose, ← pow_two, Matrix.det_one] at hd
  apply Eq.trans _ hd
  rw [Det.eq.DetToMatrix]
  rfl

@[path]
private lemma ndarray
  [CommRing α] [CharZero α]
  {X : NDArray α [n, n]}
-- given
  (h : X.T ⬝ᵥ X = NDArray.eye (α := α) n) :
-- imply
  X.det² = 1 := by
-- proof
  let XT : NDArray α [n, n] := X.T
  have h' : XT ⬝ᵥ X = NDArray.eye (α := α) n := h
  have hm : (XT ⬝ᵥ X).toMatrix = (NDArray.eye (α := α) n).toMatrix :=
    congrArg NDArray.toMatrix h'
  rw [ToMatrixDot.eq.MulToMatrixS.ndarray, ToMatrixT.eq.TToMatrix.ndarray, ToMatrixEye.eq.One.ndarray] at hm
  have hd : (X.toMatrix.transpose * X.toMatrix).det = (1 : NDArray α [] ^ (n × n)).det :=
    congrArg Matrix.det hm
  rw [Matrix.det_mul, Matrix.det_transpose, ← pow_two, Matrix.det_one] at hd
  apply Eq.trans _ hd
  rw [Det.eq.DetToMatrix.ndarray]
  rfl


-- created on 2026-09-07
-- updated on 2026-12-30
