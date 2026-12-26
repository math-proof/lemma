module
public import Theorem.MathlibExtTest.RingTheory.Polynomial.Eisenstein.AdjoinRoot.Part2
@[expose] public section
open Polynomial


namespace ConcretePadicEisenstein

section

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable (f : A[X]) (heis : f.IsEisensteinAt (IsLocalRing.maximalIdeal A))
  (hf : f.Monic) (hdeg : 0 < f.natDegree)

instance padicEisenstein_isLocalRing : IsLocalRing (AdjoinRoot padicEisenstein) :=
  AdjoinRoot.isLocalRing_of_isEisensteinAt
    padicEisenstein padicEisenstein_isEisenstein padicEisenstein_monic
      padicEisenstein_natDegree_pos

end

end ConcretePadicEisenstein
