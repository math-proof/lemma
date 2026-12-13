module
public import Mathlib.LinearAlgebra.Matrix.Defs
@[expose] public section


namespace Matrix

/-- Entrywise division of a matrix by a scalar.
`@[default_instance high]` keeps a numeral on the right as that scalar, so `A / 1`
divides every entry by `(1 : α)`. It does not divide by the identity matrix. -/
@[default_instance high]
instance [Div α] : HDiv (Matrix m n α) α (Matrix m n α) where
  hDiv A c := fun i j => A i j / c

end Matrix
