module
public import Abbrev.v1.Atlas.EllipticCurves.code.AlgebraicGeometry.Part2
@[expose] public section


section

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
variable {σ : Type*}

/-- When `I(V)` is prime, the affine function field of `V` is genuinely a
field (it is the fraction field of an integral domain). -/
noncomputable instance affineFunctionField.field_of_prime (V : Set (σ → K))
    [(vanishingIdealOfSet K V).IsPrime] :
    Field (affineFunctionField K σ V) :=
  FractionRing.field _

end
