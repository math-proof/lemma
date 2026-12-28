module
public import Theorem.v1.Atlas.ArithmeticGeometry.code.Isogenies
@[expose] public section


section

variable {R : Type*} [CommRing R] [Fintype R] (W : WeierstrassCurve R)

/-- If the base ring is finite, then the set of points of an affine Weierstrass curve
is also finite. -/
noncomputable instance WeierstrassCurve.Affine.Point.finite :
    Finite W.toAffine.Point :=
  Finite.of_injective _ (WeierstrassCurve.Affine.Point.toOption_injective W)

end
