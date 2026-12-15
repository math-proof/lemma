module
public import Mathlib.LinearAlgebra.Matrix.Defs
@[expose] public section

/-- Broadcast addition of a matrix to a batch of matrices: `(A + B) i = A + B i`. -/
instance instHAddMatrixBatch {r c b : ℕ} {α : Type*} [Add α] :
    HAdd (Matrix (Fin r) (Fin c) α) (Fin b → Matrix (Fin r) (Fin c) α)
      (Fin b → Matrix (Fin r) (Fin c) α) where
  hAdd A B i := A + B i
