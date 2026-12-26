module
public import Instance.CommGroup.InfiniteIdeleGroup
public import Instance.TopologicalSpace.InfiniteIdeleGroup
@[expose] public section


namespace NumberField.InfiniteIdeleGroup

section

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]

noncomputable instance : IsTopologicalGroup (InfiniteIdeleGroup K) := inferInstanceAs <|
  IsTopologicalGroup <| (v : InfinitePlace K) → (v.Completion)ˣ

end

end NumberField.InfiniteIdeleGroup
