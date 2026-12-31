module
public import Def.v1.Atlas.ArithmeticGeometry.code.EllipticCurves.Part4
@[expose] public section


namespace WeierstrassCurve.WeierstrassCurve.Affine.Point.WeierstrassCurve.Affine.Point

abbrev nTorsion {F : Type*} [Field F] {W : WeierstrassCurve.Affine F} [DecidableEq F]
    (n : ℕ) : AddSubgroup W.Point := nTorsionSubgroup n

end WeierstrassCurve.WeierstrassCurve.Affine.Point.WeierstrassCurve.Affine.Point
