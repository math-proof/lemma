module
public import Mathlib.RingTheory.ClassGroup
@[expose] public section
open scoped nonZeroDivisors


namespace DivisorsPicard

/-- Alternative spelling of `CartierDivisorGroupUnits` over a general domain. -/
abbrev CartierDivisorGroup' (A : Type*) [CommRing A] [IsDomain A]
    (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K] :=
  (FractionalIdeal A⁰ K)ˣ

end DivisorsPicard
