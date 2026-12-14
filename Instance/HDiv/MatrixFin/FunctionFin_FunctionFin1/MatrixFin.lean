module
public import Mathlib.LinearAlgebra.Matrix.Defs
@[expose] public section


namespace Matrix

/-- Divide each matrix row by the corresponding entry of a column vector. -/
instance instHDivMatrixColumn {m : ℕ} {n α : Type*} [Div α] :
    HDiv (Matrix (Fin m) n α) (Fin m → Fin 1 → α) (Matrix (Fin m) n α) where
  hDiv M v := fun i j => M i j / v i 0

end Matrix
