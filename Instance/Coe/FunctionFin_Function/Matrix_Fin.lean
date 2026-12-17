module
public import Mathlib.LinearAlgebra.Matrix.Defs
@[expose] public section

/-- Coerce a `Fin`-indexed matrix-shaped function to a matrix, coercing entries. -/
instance instCoeFunctionFinFunctionMatrixFin {m n : ℕ} {α β : Type*} [Coe α β] :
    Coe (Fin m → Fin n → α) (Matrix (Fin m) (Fin n) β) where
  coe A := Matrix.of fun i j => (A i j : β)
