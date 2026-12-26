module
public import Abbrev.v1.Atlas.AlgebraicGeometryI.code.Lec6FunctionFields
@[expose] public section


namespace Lec6

/-- The function field of a domain is its fraction field. -/
instance functionField.isFractionRing (R : Type*) [CommRing R] [IsDomain R] :
    IsFractionRing R (functionField R) := inferInstance

end Lec6
