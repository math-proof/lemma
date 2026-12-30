module
public import Mathlib
@[expose] public section


namespace FLT

/-- An elliptic curve over `ℚ`: a Weierstrass curve in affine form together with a
proof that it satisfies the elliptic (nonsingular) condition. -/
abbrev EllipticCurveOverQ := { E : WeierstrassCurve.Affine ℚ // E.IsElliptic }

end FLT
