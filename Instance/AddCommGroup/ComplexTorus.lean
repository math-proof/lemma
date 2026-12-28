module
public import Abbrev.ComplexLattice.Type
@[expose] public section


namespace ComplexLattice

section

variable (L : ComplexLattice)

/-- The complex torus inherits the additive group structure from the quotient
of `ℂ` by `L`. -/
instance : AddCommGroup L.complexTorus :=
  QuotientAddGroup.Quotient.addCommGroup L.toAddSubgroup

end

end ComplexLattice
