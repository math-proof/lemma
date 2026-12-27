module
public import Def.v1.Atlas.EllipticCurves.code.Divisors.Part3
@[expose] public section


namespace CurveDiv

/-- Principal divisors are divisors of degree zero. -/
abbrev PicardGroup {P : Type*} (Φ : FunctionFieldDiv P) : Type _ :=
  CurveDiv P ⧸ PrincDiv Φ

/-- Since principal divisors have degree zero, the degree map descends to a
homomorphism `Pic C → ℤ` from the Picard group. -/
abbrev PicardGroupZero {P : Type*} (Φ : FunctionFieldDiv P) : Type _ :=
  (DivZero P) ⧸ (PrincDiv Φ).addSubgroupOf (DivZero P)

end CurveDiv
