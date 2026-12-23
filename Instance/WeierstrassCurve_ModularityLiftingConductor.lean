module
public import Def.WeierstrassCurve_Semistability
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Tactic
set_option autoImplicit false


public section

-- Carved from Lemma/Definitions/Def_WeierstrassCurve_ModularityLiftingConductor.lean: instance decls only.

noncomputable section


namespace FreyPackage

open WeierstrassCurve WeierstrassCurve.Affine.Point FreyCurve

noncomputable local instance instDecEqQbarConductor :
    DecidableEq (AlgebraicClosure ℚ) := Classical.decEq _

end FreyPackage

end
