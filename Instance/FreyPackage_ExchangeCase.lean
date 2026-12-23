-- Carved from Lemma/Definitions/Def_FreyPackage_ExchangeCase.lean: instance decls only.
module

public import Def.FreyPackage.Prop.Nat
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
@[expose] public section

set_option autoImplicit false

open WeierstrassCurve WeierstrassCurve.Affine.Point

open scoped CongruenceSubgroup

namespace FreyPackage

noncomputable local instance instDecEqQbarExchangeCase :
    DecidableEq (AlgebraicClosure ℚ) := Classical.decEq _

instance (P : FreyPackage) (q : ℕ) : Decidable (P.ExchangeCongruence q) :=
  Int.decidableDvd _ _

end FreyPackage
