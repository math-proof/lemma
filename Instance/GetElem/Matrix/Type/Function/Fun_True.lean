module
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.TypeStar
public import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
public import Theorem.GetElem.EqGet.Fin.FunctionFin
@[expose] public section


namespace Matrix

/-- Row of a matrix as a plain function, so `L[i]` / `L[i][j]` read a row / an entry. -/
instance : GetElem (Matrix m n α) m (n → α) (fun _ _ => True) where
  getElem A i _ := A i

end Matrix
