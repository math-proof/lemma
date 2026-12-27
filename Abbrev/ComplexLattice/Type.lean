module
public import Def.v1.Atlas.EllipticCurves.code.Lattice.Part2
@[expose] public section


namespace ComplexLattice

/-- The complex torus `ℂ / L` for the lattice `L`. -/
abbrev complexTorus (L : ComplexLattice) : Type := ℂ ⧸ L.toAddSubgroup

end ComplexLattice
