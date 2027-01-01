module
public import Inductive.LinearAlgebra.Matrix.Determinant.LGV2
@[expose] public section


namespace LGV

/-- A lattice path as a list of steps (matching LGV1.lean's definition) -/
abbrev LatticePath' := List LatticeStep'

end LGV
