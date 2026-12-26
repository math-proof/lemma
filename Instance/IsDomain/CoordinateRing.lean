module
public import Abbrev.v1.Atlas.EllipticCurves.code.AlgebraicGeometry
@[expose] public section


section

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
variable {σ : Type*}

/-- When `I(V)` is prime, the coordinate ring `K[V]` is an integral domain. -/
instance coordinateRing.isDomain_of_prime (V : Set (σ → K))
    [(vanishingIdealOfSet K V).IsPrime] :
    IsDomain (coordinateRing K σ V) :=
  Ideal.Quotient.isDomain _

end
