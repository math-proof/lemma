module
public import Mathlib.Topology.Irreducible
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Instance.v1.Atlas.EllipticCurves.code.AlgebraicGeometry
public import Abbrev.Type.MvPolynomialFin3.Type
public import Abbrev.TypeMax.SetFunction.Type.Type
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
