module
public import Mathlib
@[expose] public section
open nonZeroDivisors


noncomputable abbrev IdealGroup (A : Type*) [CommRing A]
    (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K] : Type _ := (FractionalIdeal A⁰ K)ˣ
