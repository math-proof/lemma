module
public import Abbrev.v1.Atlas.AlgebraicGeometryI.code.Lec6FunctionFields
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Theorem.v1.Atlas.EllipticCurves.code.Isogenies
@[expose] public section


namespace Lec6

/-- The function field of a domain is a field. -/
noncomputable instance functionField.field (R : Type*) [CommRing R] [IsDomain R] :
    Field (functionField R) := inferInstance

end Lec6

universe u

namespace WeierstrassCurve.Affine

variable {F : Type u} [Field F] (W : WeierstrassCurve.Affine F)

/-- The function field of a Weierstrass curve is a field. -/
noncomputable instance : Field W.FunctionField := inferInstance

end WeierstrassCurve.Affine
