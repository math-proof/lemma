-- Carved from Lemma/Definitions/Def_CuspForm_Newforms.lean: instance decls only.
module

public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
@[expose] public section

set_option autoImplicit false

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine.Point
open ModularFormClass


namespace FreyPackage

open CuspForm

noncomputable local instance instDecEqQbarNewforms :
    DecidableEq (AlgebraicClosure ℚ) := Classical.decEq _

end FreyPackage

end
