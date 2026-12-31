module
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
@[expose] public section


namespace WeierstrassCurve

abbrev EllipticCurve' (k : Type*) [CommRing k] := { W : WeierstrassCurve k // W.IsElliptic }

end WeierstrassCurve
