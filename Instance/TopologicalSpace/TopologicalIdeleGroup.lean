module
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.Topology.Algebra.Group.Units
public import Def.NumberTheory.NumberField.Idele.Part3
@[expose] public section

noncomputable section

open scoped RestrictedProduct NumberField.AdeleRing

namespace NumberField

open InfinitePlace AbsoluteValue.Completion InfinitePlace.Completion IsDedekindDomain

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]

namespace TopologicalIdeleGroup

instance instTopologicalSpaceTopologicalIdeleGroup : TopologicalSpace (TopologicalIdeleGroup R K) := inferInstanceAs <|
  TopologicalSpace (InfiniteIdeleGroup K × FiniteIdeleGroup R K)

end TopologicalIdeleGroup
end NumberField
