module
public import Mathlib.LinearAlgebra.Matrix.Defs
@[expose] public section


namespace Matrix

/-- Entrywise multiplication of a matrix by a scalar on the right. -/
instance [Mul α] : HMul (Matrix m n α) α (Matrix m n α) where
  hMul A c := fun i j => A i j * c

end Matrix
