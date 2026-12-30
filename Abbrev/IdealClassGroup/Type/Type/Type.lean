module
public import Mathlib.RingTheory.FractionalIdeal.Operations
@[expose] public section


namespace IdealClassGroup

open nonZeroDivisors FractionalIdeal in
/-- The group of invertible fractional ideals of `R` in its field of fractions `K`. -/
abbrev InvertibleFractionalIdeals (R : Type*) [CommRing R] (K : Type*) [Field K]
    [Algebra R K] := (FractionalIdeal R⁰ K)ˣ

end IdealClassGroup
