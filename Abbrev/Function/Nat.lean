module
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
@[expose] public section


abbrev multiplicationByN {G : Type*} [AddCommGroup G] (n : ℕ) : G →+ G :=
  nsmulAddMonoidHom n
