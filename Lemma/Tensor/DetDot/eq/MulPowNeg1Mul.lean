import Lemma.Tensor.Det.eq.DetToMatrix
import Lemma.Tensor.DetAppendHstackS.eq.PowNeg1
import Lemma.Tensor.SEqDotS.of.SEq
import Lemma.Tensor.ToMatrixDot.eq.MulToMatrixS
import Def.Tensor.Tensor.Nat
open Tensor


private lemma det_eq_toMatrix_add_comm
  [CommRing α]
  {m n : ℕ}
-- given
  (X : Tensor α [m + n, n + m]) :
-- imply
  (X.det : Tensor α []) = (cast (by simp [Nat.add_comm]) X : Tensor α [n + m, n + m]).toMatrix.det := by
-- proof
  unfold Tensor.det
  rw [dite_eq_right (by simp : ¬[m + n, n + m].length > 2)]
  rw [dite_eq_right (by simp : ¬[m + n, n + m].length < 2)]
  simp [Nat.add_comm m n]

private lemma ndarray_det_eq_toMatrix_add_comm
  [CommRing α]
  {m n : ℕ}
-- given
  (X : NDArray α [m + n, n + m]) :
-- imply
  (X.det : NDArray α []) = (cast (by simp [Nat.add_comm]) X : NDArray α [n + m, n + m]).toMatrix.det := by
-- proof
  unfold NDArray.det
  rw [dite_eq_right (by simp : ¬[m + n, n + m].length > 2)]
  rw [dite_eq_right (by simp : ¬[m + n, n + m].length < 2)]
  simp [Nat.add_comm m n]

private lemma toMatrix_det_cast_square
  [CommRing α]
  {a b : ℕ}
-- given
  (h : a = b)
  (X : Tensor α [a, a]) :
-- imply
  X.toMatrix.det = (cast (by rw [h]) X : Tensor α [b, b]).toMatrix.det := by
-- proof
  subst h
  rfl

private lemma ndarray_toMatrix_det_cast_square
  [CommRing α]
  {a b : ℕ}
-- given
  (h : a = b)
  (X : NDArray α [a, a]) :
-- imply
  X.toMatrix.det = (cast (by rw [h]) X : NDArray α [b, b]).toMatrix.det := by
-- proof
  subst h
  rfl

private lemma toMatrix_det_eq_toMatrix_det_cast
  [CommRing α]
  {m n : ℕ}
-- given
  (X : Tensor α [m + n, n + m]) :
-- imply
  (cast (by simp [Nat.add_comm]) X : Tensor α [n + m, n + m]).toMatrix.det = (cast (congrArg (fun t => Tensor α [m + n, t]) (Nat.add_comm n m)) X).toMatrix.det := by
-- proof
  apply Eq.trans (toMatrix_det_cast_square (Nat.add_comm n m) (cast (by simp [Nat.add_comm]) X : Tensor α [n + m, n + m]))
  apply congrArg Matrix.det
  apply congrArg Tensor.toMatrix
  apply eq_of_heq
  apply HEq.trans (cast_heq _ _)
  apply HEq.trans (cast_heq _ _)
  exact (cast_heq _ _).symm

private lemma ndarray_toMatrix_det_eq_toMatrix_det_cast
  [CommRing α]
  {m n : ℕ}
-- given
  (X : NDArray α [m + n, n + m]) :
-- imply
  (cast (by simp [Nat.add_comm]) X : NDArray α [n + m, n + m]).toMatrix.det = (cast (congrArg (fun t => NDArray α [m + n, t]) (Nat.add_comm n m)) X).toMatrix.det := by
-- proof
  apply Eq.trans (ndarray_toMatrix_det_cast_square (Nat.add_comm n m) (cast (by simp [Nat.add_comm]) X : NDArray α [n + m, n + m]))
  apply congrArg Matrix.det
  apply congrArg NDArray.toMatrix
  apply eq_of_heq
  apply HEq.trans (cast_heq _ _)
  apply HEq.trans (cast_heq _ _)
  exact (cast_heq _ _).symm

@[path]
private lemma main
  [CommRing α] [CharZero α]
  {m n : ℕ}
-- given
  (A : Tensor α [m + n, m + n]) :
-- imply
  (A ⬝ᵥ Tensor.vstack ((0 : Tensor α [m, n]).hstack (Tensor.eye m)) ((Tensor.eye n).hstack (0 : Tensor α [n, m]))).det = (-1) ^ (m * n) * id (α := Tensor α []) A.det := by
-- proof
  let P := Tensor.vstack ((0 : Tensor α [m, n]).hstack (Tensor.eye m)) ((Tensor.eye n).hstack (0 : Tensor α [n, m]))
  let Pcast : Tensor α [m + n, m + n] :=
    cast (congrArg (fun t => Tensor α [m + n, t]) (Nat.add_comm n m)) P
  have hs : [m + n, n + m] = [m + n, m + n] := by
    rw [Nat.add_comm n m]
  have hPcast : Pcast = cast (congrArg (Tensor α) hs) P := by
    simp [Pcast]
  have hdot : A ⬝ᵥ P ≃ A ⬝ᵥ Pcast := by
    rw [hPcast]
    exact SEqDotS.of.SEq.left (Bool.SEq_Cast.of.Eq hs P) A
  have hAP :
    cast (congrArg (fun t => Tensor α [m + n, t]) (Nat.add_comm n m)) (A ⬝ᵥ P) =
      A ⬝ᵥ Pcast := by
    apply Eq.trans _ (SEq.cast hdot)
    apply eq_of_heq
    apply HEq.trans (cast_heq _ _)
    exact (cast_heq _ _).symm
  apply Eq.trans (det_eq_toMatrix_add_comm (A ⬝ᵥ P))
  apply Eq.trans (toMatrix_det_eq_toMatrix_det_cast (A ⬝ᵥ P))
  rw [hAP]
  apply Eq.trans (congrArg Matrix.det (ToMatrixDot.eq.MulToMatrixS A Pcast))
  rw [Matrix.det_mul]
  rw [← Det.eq.DetToMatrix A]
  have hP : Pcast.toMatrix.det = (P.det : Tensor α []) := by
    apply Eq.trans (toMatrix_det_eq_toMatrix_det_cast P).symm
    exact (det_eq_toMatrix_add_comm P).symm
  rw [hP, DetAppendHstackS.eq.PowNeg1]
  simp only [id]
  erw [mul_comm, Tensor.Mul]
  rfl

@[path]
private lemma ndarray
  [CommRing α] [CharZero α]
  {m n : ℕ}
-- given
  (A : NDArray α [m + n, m + n]) :
-- imply
  (A ⬝ᵥ NDArray.vstack ((0 : NDArray α [m, n]).hstack (NDArray.eye m)) ((NDArray.eye n).hstack (0 : NDArray α [n, m]))).det = (-1) ^ (m * n) * id (α := NDArray α []) A.det := by
-- proof
  let P := NDArray.vstack ((0 : NDArray α [m, n]).hstack (NDArray.eye m)) ((NDArray.eye n).hstack (0 : NDArray α [n, m]))
  let Pcast : NDArray α [m + n, m + n] :=
    cast (congrArg (fun t => NDArray α [m + n, t]) (Nat.add_comm n m)) P
  have hs : [m + n, n + m] = [m + n, m + n] := by
    rw [Nat.add_comm n m]
  have hPcast : Pcast = cast (congrArg (NDArray α) hs) P := by
    simp [Pcast]
  have hdot : (A ⬝ᵥ P) ＝ (A ⬝ᵥ Pcast) := by
    rw [hPcast]
    exact SEqDotS.of.SEq.ndarray_left (Bool.SEq_Cast.of.Eq hs P) A
  have hAP :
    cast (congrArg (fun t => NDArray α [m + n, t]) (Nat.add_comm n m)) (A ⬝ᵥ P) =
      A ⬝ᵥ Pcast := by
    apply Eq.trans _ (SEq.cast hdot)
    apply eq_of_heq
    apply HEq.trans (cast_heq _ _)
    exact (cast_heq _ _).symm
  apply Eq.trans (ndarray_det_eq_toMatrix_add_comm (A ⬝ᵥ P))
  apply Eq.trans (ndarray_toMatrix_det_eq_toMatrix_det_cast (A ⬝ᵥ P))
  rw [hAP]
  apply Eq.trans (congrArg Matrix.det (ToMatrixDot.eq.MulToMatrixS.ndarray A Pcast))
  rw [Matrix.det_mul]
  rw [← Det.eq.DetToMatrix.ndarray A]
  have hP : Pcast.toMatrix.det = (P.det : NDArray α []) := by
    apply Eq.trans (ndarray_toMatrix_det_eq_toMatrix_det_cast P).symm
    exact (ndarray_det_eq_toMatrix_add_comm P).symm
  rw [hP, DetAppendHstackS.eq.PowNeg1.ndarray]
  simp only [id]
  erw [mul_comm, Tensor.Mul.ndarray]
  rfl


-- created on 2020-08-19
-- updated on 2026-09-06
-- updated on 2026-12-29
