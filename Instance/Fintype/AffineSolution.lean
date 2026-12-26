module
public import Abbrev.MathlibExtTest.AlgebraicGeometry.EllipticCurve.PointCount
@[expose] public section


namespace WeierstrassCurve.Affine.PointCountTest.ZModFive

instance : Fintype AffineSolution :=
  Fintype.subtype (Finset.univ.filter fun xy : ZMod 5 × ZMod 5 => xy.2 ^ 2 = xy.1 ^ 3 + 1)
    (by simp)

end WeierstrassCurve.Affine.PointCountTest.ZModFive
