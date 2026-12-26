module
public import Abbrev.v1.Atlas.AlgebraicGeometryI.code.Lec6FunctionFields
@[expose] public section


namespace Lec6

/-- The domain `R` is an algebra over its function field. -/
instance functionField.algebra (R : Type*) [CommRing R] [IsDomain R] :
    Algebra R (functionField R) := inferInstance

end Lec6
