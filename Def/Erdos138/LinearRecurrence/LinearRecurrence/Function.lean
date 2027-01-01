module
public import Mathlib
@[expose] public section


noncomputable def Erdos138.recurrenceMap {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (E : LinearRecurrence R) : LinearRecurrence S := {
  order := E.order
  coeffs i := f (E.coeffs i),

  }

