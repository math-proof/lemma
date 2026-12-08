module
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.TypeStar
public import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
public import Theorem.GetElem.EqGet.Fin.FunctionFin
public import Instance.GetElem.Matrix.Type.Function.Fun_True
@[expose] public section


namespace Matrix

@[simp] theorem getElem_apply (A : Matrix m n α) (i : m) :
    A[i] = A i :=
  rfl

end Matrix
