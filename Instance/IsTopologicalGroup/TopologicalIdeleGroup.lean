module
public import Instance.CommGroup.TopologicalIdeleGroup
public import Instance.TopologicalSpace.TopologicalIdeleGroup
@[expose] public section

noncomputable section

open scoped RestrictedProduct NumberField.AdeleRing

namespace NumberField

open InfinitePlace AbsoluteValue.Completion InfinitePlace.Completion IsDedekindDomain

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]

namespace TopologicalIdeleGroup

instance instIsTopologicalGroupTopologicalIdeleGroup : IsTopologicalGroup (TopologicalIdeleGroup R K) := inferInstanceAs <|
  IsTopologicalGroup (InfiniteIdeleGroup K × FiniteIdeleGroup R K)

end TopologicalIdeleGroup
end NumberField
