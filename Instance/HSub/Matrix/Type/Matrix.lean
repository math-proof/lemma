module
public import Mathlib.LinearAlgebra.Matrix.Defs
@[expose] public section


namespace Matrix

/-- Entrywise subtraction of a scalar from a matrix.
`@[default_instance high]` keeps a numeral on the right as that scalar, so `A - 1`
subtracts `(1 : α)` from every entry. It does not subtract the identity matrix. -/
@[default_instance high]
instance [Sub α] : HSub (Matrix m n α) α (Matrix m n α) where
  hSub A c := fun i j => A i j - c

end Matrix
