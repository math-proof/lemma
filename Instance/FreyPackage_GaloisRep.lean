-- Carved from Lemma/Definitions/Def_FreyPackage_GaloisRep.lean: instance decls only.
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Tactic
@[expose] public section

set_option autoImplicit false

universe r s v


namespace FreyPackage

open WeierstrassCurve.Affine.Point
open scoped WeierstrassCurve.Affine

noncomputable local instance instDecEqQbarRepresentation : DecidableEq (AlgebraicClosure ℚ) :=
  Classical.decEq _

end FreyPackage
