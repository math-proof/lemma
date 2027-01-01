module
public import Mathlib
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section1
@[expose] public section
open CategoryTheory AlgebraicTopology Limits AlgebraicTopologyI MonoidalCategory


namespace SingularCohomology

/-- The integral singular chain complex `C_*(X; ℤ)` of `X`. -/
noncomputable abbrev singularChainZ (X : TopCat.{0}) : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ((singularChainComplexFunctor.{0} (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).obj X

end SingularCohomology
