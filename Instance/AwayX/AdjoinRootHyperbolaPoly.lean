module
public import Def.v1.Atlas.AlgebraicGeometryI.code.ConicRational.Part2
@[expose] public section


namespace ConicRational

section

variable (k : Type*) [CommRing k]

/-- The hyperbola coordinate ring is the localization of `k[X]` at `X`. -/
instance hyperbolaIsLocalization :
    IsLocalization.Away (Polynomial.X : Polynomial k)
    (AdjoinRoot (hyperbolaPoly k)) :=
  adjoinRoot_isLocalization (Polynomial k) Polynomial.X

end

end ConicRational
