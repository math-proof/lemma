module
public import Theorem.NumberTheory.NumberField.Idele.Part2
@[expose] public section


namespace NumberField.FiniteIdeleGroup

section

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]

open InfinitePlace AbsoluteValue.Completion InfinitePlace.Completion IsDedekindDomain in
instance : IsTopologicalGroup (FiniteIdeleGroup R K) :=
  haveI : Fact (∀ v : HeightOneSpectrum R,
      IsOpen (localIntegralUnitSubgroup R K v : Set ((v.adicCompletion K)ˣ))) :=
    ⟨isOpen_localIntegralUnitSubgroup R K⟩
  RestrictedProduct.isTopologicalGroup
    (fun v : HeightOneSpectrum R ↦ (v.adicCompletion K)ˣ)

end

end NumberField.FiniteIdeleGroup
