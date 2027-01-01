module
public import Mathlib.Data.Matrix.Basic
public import Def.Stack.Unexpander
public import Def.Tensor.Matrix_Fin
@[expose] public section


/-- Rank-2 tensor whose entries are the matrix entries, row by row. -/
def Matrix.toTensor {m n : ℕ} {α : Type*} (A : Matrix (Fin m) (Fin n) α) : Tensor α [m, n] :=
  [i < m] [j < n] (A i j)
