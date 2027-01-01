module
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
@[expose] public section


namespace CanonicalSheafDef

/-- The conormal module of an ideal `I ⊆ A`, namely `I / I²`. -/
abbrev conormalModule.{u} (A : Type u) [CommRing A] (I : Ideal A) : Type u :=
  I.Cotangent

end CanonicalSheafDef
