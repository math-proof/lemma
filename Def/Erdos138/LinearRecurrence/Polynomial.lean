module
public import Mathlib
@[expose] public section


noncomputable def Erdos138.recurrenceOfMonic {R : Type*} [CommRing R]
    (P : Polynomial R) : LinearRecurrence R := {
  order := P.natDegree
  coeffs i := -P.coeff i,

  }

