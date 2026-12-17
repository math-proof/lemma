module
public import Mathlib.Data.Matrix.Mul
public import Notation.Infixr.Dot
@[expose] public section

/-- Per-batch matrix multiplication: `(A ⬝ B) i = A i * B i`. -/
instance (priority := high + 1) instDotBatchMatrix {b m k n : ℕ} {α : Type*}
    [Mul α] [AddCommMonoid α] :
    Dot (Fin b → Matrix (Fin m) (Fin k) α)
        (Fin b → Matrix (Fin k) (Fin n) α)
        (Fin b → Matrix (Fin m) (Fin n) α) where
  dot A B i := A i * B i
