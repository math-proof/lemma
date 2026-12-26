module
public import Def.NumberTheory.NumberField.Idele.Part2
@[expose] public section


namespace NumberField.InfiniteIdeleGroup

section

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]

noncomputable instance : TopologicalSpace (InfiniteIdeleGroup K) := inferInstanceAs <|
  TopologicalSpace <| (v : InfinitePlace K) → (v.Completion)ˣ

end

end NumberField.InfiniteIdeleGroup
