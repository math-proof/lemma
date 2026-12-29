module
public import Def.v1.Atlas.AlgebraicGeometryI.code.DivisorsPicard.Part3
@[expose] public section


namespace DivisorsPicard

open scoped nonZeroDivisors in
/-- The Picard group as the quotient `DC / principals`, the abelian group from
Cor 19. -/
abbrev PicardGroupQuot (A : Type*) [CommRing A] [IsDomain A]
    [IsDedekindDomain A] (K : Type*) [Field K] [Algebra A K]
    [IsFractionRing A K] :=
  (FractionalIdeal A⁰ K)ˣ ⧸ PrincipalCartierDivisors A K

end DivisorsPicard
