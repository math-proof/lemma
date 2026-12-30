module
public import Inductive.LinearAlgebra.Matrix.Determinant.LGV1
@[expose] public section


namespace LGV1

/-- A lattice path is a list of steps.
    
    This type is equivalent to `LGV.LatticePath'` defined in LGV2.lean.
    Conversion functions are provided:
    - `latticePathToLatticePath' : LatticePath → LGV.LatticePath'`
    - `latticePath'ToLatticePath : LGV.LatticePath' → LatticePath`
    - `latticePathToLatticePath'_endpoint` proves endpoint preservation -/
abbrev LatticePath := List LatticeStep

end LGV1
