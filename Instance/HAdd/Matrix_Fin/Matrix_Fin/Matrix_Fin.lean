module
public import Mathlib.LinearAlgebra.Matrix.Defs
@[expose] public section


/-- Left-row-shape addition: align the common row prefix and zero-pad missing rows.
Low priority, so Mathlib's homogeneous `HAdd` wins when the row counts agree. -/
instance (priority := low) instHAddMatrixFinLeft
  {l l' n : ℕ} {α : Type*} [Add α] [Zero α] :
    HAdd (Matrix (Fin l) (Fin n) α) (Matrix (Fin l') (Fin n) α)
      (Matrix (Fin l) (Fin n) α) where
  hAdd A B := fun i j =>
    A i j + if h : (i : ℕ) < l' then B ⟨i, h⟩ j else 0
