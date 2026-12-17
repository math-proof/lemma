module
public import Class.Transpose
public import Mathlib.LinearAlgebra.Matrix.Defs
@[expose] public section

/-- Transpose each matrix in a batch: `(Aᵀ) p = (A p)ᵀ`. -/
instance (priority := high + 1) instTransposeBatchMatrix {b m n : ℕ} {α : Type*} :
    Transpose (Fin b → Matrix (Fin m) (Fin n) α) (Fin b → Matrix (Fin n) (Fin m) α) where
  transpose A p := Matrix.transpose (A p)
