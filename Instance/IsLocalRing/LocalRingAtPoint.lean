module
public import Abbrev.v1.Atlas.ArithmeticGeometry.code.ValuationRings
@[expose] public section


section

variable {R : Type*} [CommRing R] {k : Type*} [Field k]

instance localRingAtPoint_isLocalRing (φ : R →+* k)
    [(maximalIdealAtPoint φ).IsPrime] :
    IsLocalRing (localRingAtPoint φ) :=
  inferInstance

end
