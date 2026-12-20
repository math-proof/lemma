import Lemma.Tensor.Div.eq.Div_GetData_0
import Lemma.Tensor.DivStack.eq.Stack_Div
import Lemma.Tensor.Eq_Stack
open Tensor


@[path, fin, comm, fin.comm]
private lemma scalar
  [Div α]
-- given
  (X : Tensor α (n :: s))
  (a : α)
  (i : Fin n) :
-- imply
  (X / a)[i] = X[i] / a := by
-- proof
  conv in (X / a)[i] =>
    rw [Eq_Stack X]
  erw [DivStack.eq.Stack_Div.scalar]
  have := EqGetStack.fin fun i : Fin n => X[i] / a
  simp [GetElem.getElem] at this ⊢
  erw [this]

@[path, comm]
private lemma ndarray_scalar
  [Div α]
-- given
  (X : NDArray α (n :: s))
  (a : α)
  (i : Fin n) :
-- imply
  (X / a)[i] = X[i] / a := by
-- proof
  rfl

/--
attribute generated:
- [path](?lemma=Tensor.GetDiv.eq.DivGet)
- [fin](?lemma=Tensor.GetDiv.eq.DivGet.fin)
- [comm](?lemma=Tensor.DivGet.eq.GetDiv)
- [fin.comm](?lemma=Tensor.DivGet.eq.GetDiv.fin)
-/
@[path, fin, comm, fin.comm]
private lemma main
  [Div α]
-- given
  (X : Tensor α (n :: s))
  (A : Tensor α [])
  (i : Fin n) :
-- imply
  (X / A)[i] = X[i] / A := by
-- proof
  rw [Div.eq.Div_GetData_0]
  rw [scalar]
  rw [← Div.eq.Div_GetData_0]

@[path, comm]
private lemma ndarray
  [Div α]
-- given
  (X : NDArray α (n :: s))
  (A : NDArray α [])
  (i : Fin n) :
-- imply
  (X / A)[i] = X[i] / A := by
-- proof
  rw [Div.eq.Div_GetData_0.ndarray]
  rw [ndarray_scalar]
  rw [← Div.eq.Div_GetData_0.ndarray]


-- created on 2025-09-24
-- updated on 2026-12-20
