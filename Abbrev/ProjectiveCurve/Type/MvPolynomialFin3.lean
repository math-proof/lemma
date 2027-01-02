module
public import Def.v1.Atlas.EllipticCurves.code.Isogenies
public import Abbrev.v1.Atlas.EllipticCurves.code.Isogenies
@[expose] public section


namespace ProjectiveCurve

/-- The coordinate ring of the affine chart `{Z = 1}` of a projective plane curve
defined by a homogeneous polynomial `f ∈ k[X₀, X₁, X₂]`. -/
noncomputable abbrev CoordinateRingOfHomog.{u} {k : Type u} [CommRing k] (f : MvPolynomial (Fin 3) k) : Type u :=
  CoordinateRing (dehomogenize f)

/-- The function field of a projective plane curve obtained as the fraction field
of the affine coordinate ring of its `{Z = 1}` chart. -/
noncomputable abbrev FunctionFieldOfHomog.{u} {k : Type u} [CommRing k] (f : MvPolynomial (Fin 3) k) : Type u :=
  FunctionField (dehomogenize f)

end ProjectiveCurve
