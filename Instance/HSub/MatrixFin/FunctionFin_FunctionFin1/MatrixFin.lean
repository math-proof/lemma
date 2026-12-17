module
public import Mathlib.LinearAlgebra.Matrix.Defs
@[expose] public section


namespace Matrix

/-- Subtract each matrix row by the corresponding entry of a column vector. -/
instance instHSubMatrixColumn {m : ℕ} {n α : Type*} [Sub α] :
    HSub (Matrix (Fin m) n α) (Fin m → Fin 1 → α) (Matrix (Fin m) n α) where
  hSub M v := fun i j => M i j - v i 0

end Matrix
