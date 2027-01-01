module
public import Mathlib
@[expose] public section
open nonZeroDivisors


noncomputable abbrev IdealGroup (A : Type*) [CommRing A]
    (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K] : Type _ := (FractionalIdeal A⁰ K)ˣ

/-- Convenient abbreviation `FractionalOIdeal R K` for the type of fractional `R`-ideals
in the fraction field `K`. -/
abbrev FractionalOIdeal (R : Type*) [CommRing R] [IsDomain R] (K : Type*) [Field K]
    [Algebra R K] [IsFractionRing R K] :=
  FractionalIdeal R⁰ K

abbrev ClosedPoint (G : Type*) (C : Type*) [Group G] [MulAction G C] :=
  MulAction.orbitRel.Quotient G C
