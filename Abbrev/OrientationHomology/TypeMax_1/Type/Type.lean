module
public import Theorem.Set.Atlas.v1.AlgebraicTopologyI.code.CupProductHelpers
@[expose] public section
open CategoryTheory AlgebraicTopology SingularCohomology Limits


namespace OrientationHomology

/-- A *local coefficient system of `R`-modules over `B`*: a functor from the
fundamental groupoid of `B` to `R`-modules. -/
abbrev LocalCoefficientSystem (B : Type*) [TopologicalSpace B]
    (R : Type*) [CommRing R] :=
  FundamentalGroupoid B ⥤ ModuleCat.{0} R

end OrientationHomology
