module
public import Abbrev.LinearAlgebra.Matrix.Determinant.LGV1
@[expose] public section


namespace LGV1

/-- A k-vertex is a k-tuple of lattice points.
    Label: def.lgv.path-tups (a) -/
abbrev kVertex (k : ℕ) := Fin k → LatticePoint

end LGV1
