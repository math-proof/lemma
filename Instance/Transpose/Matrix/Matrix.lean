module
public import Class.Transpose
public import Mathlib.LinearAlgebra.Matrix.Defs


@[expose] public section


/-- Transpose a matrix by swapping its row and column indices. -/
instance instTransposeMatrix {m n : Type*} {α : Type*} :
    Transpose (Matrix m n α) (Matrix n m α) where
  transpose := Matrix.transpose
