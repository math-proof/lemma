import Lemma.Tensor.Mul.eq.Mul_GetData_0
import Lemma.Tensor.MulStack.eq.Stack_Mul
open Tensor


@[path, fin]
private lemma scalar
  [Mul α]
-- given
  (X : Tensor α (n :: s))
  (a : α)
  (i : Fin n) :
-- imply
  (X * a)[i] = X[i] * a := by
-- proof
  conv in (X * a)[i] =>
    rw [Eq_Stack X]
  erw [MulStack.eq.Stack_Mul.scalar]
  have := EqGetStack.fin fun i : Fin n => X[i] * a
  simp [GetElem.getElem] at this ⊢
  erw [this]

@[path]
private lemma ndarray_scalar
  [Mul α]
-- given
  (X : NDArray α (n :: s))
  (a : α)
  (i : Fin n) :
-- imply
  (X * a)[i] = X[i] * a := by
-- proof
  rfl

/--
attribute generated:
- [path](?lemma=Tensor.GetMul.eq.MulGet)
- [fin](?lemma=Tensor.GetMul.eq.MulGet.fin)
-/
@[path, fin]
private lemma main
  [Mul α]
-- given
  (X : Tensor α (n :: s))
  (A : Tensor α [])
  (i : Fin n) :
-- imply
  (X * A)[i] = X[i] * A := by
-- proof
  rw [Mul.eq.Mul_GetData_0]
  rw [scalar]
  rw [← Mul.eq.Mul_GetData_0]

@[path]
private lemma ndarray
  [Mul α]
-- given
  (X : NDArray α (n :: s))
  (A : NDArray α [])
  (i : Fin n) :
-- imply
  (X * A)[i] = X[i] * A := by
-- proof
  rw [Mul.eq.Mul_GetData_0.ndarray]
  rw [ndarray_scalar]
  rw [← Mul.eq.Mul_GetData_0.ndarray]


-- created on 2025-12-06
-- updated on 2026-12-22
