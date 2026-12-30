module
public import Mathlib.RingTheory.ClassGroup
@[expose] public section
open scoped nonZeroDivisors


namespace DivisorsPicard

/-- The Cartier divisor group `DC(A)` (Def 30, Lec 15), realized as the units of
the monoid of fractional ideals. -/
abbrev CartierDivisorGroupUnits (A : Type*) [CommRing A] [IsDomain A]
    [IsDedekindDomain A] (K : Type*) [Field K] [Algebra A K]
    [IsFractionRing A K] := (FractionalIdeal A⁰ K)ˣ

end DivisorsPicard
