module
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
@[expose] public section


namespace WeierstrassCurve

abbrev IsShortWeierstrass {R : Type*} [CommRing R] (W : WeierstrassCurve R) : Prop :=
  W.IsShortNF

end WeierstrassCurve
