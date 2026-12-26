module
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
@[expose] public section


namespace WeierstrassCurve.Affine.Point

section

variable {R : Type u} [CommRing R] (W : Affine R)

/-- The nonsingular points of a Weierstrass curve over a finite commutative ring form a finite
type. The point at infinity is included. -/
instance instFinitePoint [Finite R] : Finite W.Point := by
  let _ : Finite (WithZero {xy : Prod R R // W.Nonsingular xy.1 xy.2}) :=
    inferInstanceAs (Finite (Option {xy : Prod R R // W.Nonsingular xy.1 xy.2}))
  exact Finite.of_injective W.nonsingularPointEquiv W.nonsingularPointEquiv.injective

end

end WeierstrassCurve.Affine.Point
