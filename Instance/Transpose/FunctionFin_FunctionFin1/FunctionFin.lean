module
public import Class.Transpose
public import Mathlib.Data.Nat.Init
@[expose] public section


/-- Read the single column of a column matrix as a row vector. -/
instance (priority := high) instTransposeMatrixFinFin1 {n : ℕ} {α : Type*} :
    Transpose (Fin n → Fin 1 → α) (Fin n → α) where
  transpose c := fun i => c i 0
