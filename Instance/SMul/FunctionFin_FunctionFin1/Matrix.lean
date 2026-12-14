module
public import Mathlib.LinearAlgebra.Matrix.Defs
@[expose] public section


namespace Matrix

/-- Scale row `i` of a matrix by the `i`-th entry of a column vector. -/
instance [Mul α] : SMul (Fin m → Fin 1 → α) (Matrix (Fin m) n α) where
  smul v A := fun i j => v i 0 * A i j

end Matrix
