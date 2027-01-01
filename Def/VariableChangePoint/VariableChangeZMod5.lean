module
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
@[expose] public section
open WeierstrassCurve


/-- Translation by one in the affine `x` coordinate. -/
def MathlibExtTest.AlgebraicGeometry.EllipticCurve.VariableChangePoint.change :
    VariableChange (ZMod 5) :=
  ⟨1, 1, 0, 0⟩
