module
public import Theorem.MathlibExtTest.RingTheory.Polynomial.Eisenstein.AdjoinRoot.Part2
@[expose] public section
open Polynomial


namespace ConcretePadicEisenstein

section

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable (f : A[X]) (heis : f.IsEisensteinAt (IsLocalRing.maximalIdeal A))
  (hf : f.Monic) (hdeg : 0 < f.natDegree)

instance padicEisenstein_isDomain : IsDomain (AdjoinRoot padicEisenstein) :=
  AdjoinRoot.isDomain_of_prime
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp
      (padicEisenstein_isEisenstein.irreducible
        (IsLocalRing.maximalIdeal.isMaximal PadicA).isPrime
        padicEisenstein_monic.isPrimitive padicEisenstein_natDegree_pos))

end

end ConcretePadicEisenstein
