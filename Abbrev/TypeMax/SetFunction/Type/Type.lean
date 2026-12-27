module
public import Abbrev.v1.Atlas.EllipticCurves.code.AlgebraicGeometry
@[expose] public section


/-- The affine function field of an affine algebraic set `V`: the fraction
field of its coordinate ring `K[V]`. -/
abbrev affineFunctionField (K : Type*) [Field K]
    (σ : Type*) (V : Set (σ → K)) :=
  FractionRing (coordinateRing K σ V)
