module
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section26.Part2
@[expose] public section


namespace SingularCohomology

/-- The underlying linear map of the zeroth coboundary
`d^0 : C^0(X; N) → C^1(X; N)`. -/
noncomputable abbrev d0Hom (X : TopCat.{0}) (N : ModuleCat.{0} ℤ) :=
  ((singularCochainComplex ℤ X N).sc' 0 0 1).g.hom

end SingularCohomology
