module
public import Def.v1.Atlas.NumberTheoryI.code.ArtinUnramified.Part12
@[expose] public section

noncomputable def ArtinUnramified.herbrandQuotientUnitsValue
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] [FiniteDimensional K L]
    [Fintype (L ≃ₐ[K] L)] [IsCyclic (L ≃ₐ[K] L)] : ℚ :=
  (Nat.card (ArtinUnramified.tateH0Units K L) : ℚ) /
    (Nat.card (ArtinUnramified.tateMinus1Units K L) : ℚ)
