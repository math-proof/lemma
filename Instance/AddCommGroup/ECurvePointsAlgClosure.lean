module
public import Def.v1.Atlas.ArithmeticGeometry.code.GaloisCohomology.Part7
@[expose] public section
open scoped Classical in


/-- The group structure on $E(\bar k)$ coming from the Weierstrass curve's affine point group law. -/
noncomputable instance instAddCommGroupECurvePointsAlgClosure (k : Type*) [Field k]
    (W : WeierstrassCurve k) :
    AddCommGroup (ECurvePointsAlgClosure k W) :=
  WeierstrassCurve.Affine.Point.instAddCommGroup (F := AlgebraicClosure k)
