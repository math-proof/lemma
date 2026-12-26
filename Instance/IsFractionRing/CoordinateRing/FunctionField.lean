module
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Theorem.v1.Atlas.EllipticCurves.code.Isogenies
@[expose] public section

universe u

namespace WeierstrassCurve.Affine

variable {F : Type u} [Field F] (W : WeierstrassCurve.Affine F)

/-- The function field of a Weierstrass curve is the fraction field of its
coordinate ring. -/
noncomputable instance : IsFractionRing W.CoordinateRing W.FunctionField := inferInstance

end WeierstrassCurve.Affine
