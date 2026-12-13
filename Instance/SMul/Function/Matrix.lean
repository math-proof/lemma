module
public import Mathlib.LinearAlgebra.Matrix.Defs
@[expose] public section


namespace Matrix

/-- Scale column `j` of a matrix by the `j`-th entry of a vector. No summation. -/
instance [Mul α] : SMul (n → α) (Matrix m n α) where
  smul v A := fun i j => v j * A i j

end Matrix
