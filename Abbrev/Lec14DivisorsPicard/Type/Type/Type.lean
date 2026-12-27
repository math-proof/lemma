module
public import Def.v1.Atlas.AlgebraicGeometryI.code.CartierDivisorGroup
@[expose] public section


namespace Lec14DivisorsPicard

/-- Algebraic form of the Cartier divisor group attached to a Dedekind domain `A`
with fraction field `K`. -/
abbrev cartierDivisorGroupAlg (A : Type*) [CommRing A] (K : Type*) [Field K] [Algebra A K] := CartierDivisorGroup A K

end Lec14DivisorsPicard
