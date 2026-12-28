module
public import Def.ArtinUnramified.SubgroupUnits.Type.Type
public import Def.v1.Atlas.NumberTheoryI.code.ArtinUnramified
@[expose] public section


noncomputable def ArtinUnramified.normUnitsIndex (K L : Type*) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] [FiniteDimensional K L] : ℕ :=
  (ArtinUnramified.normImageUnits K L).index

noncomputable def ArtinUnramified.principalFixedIndex (K L : Type*) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] [FiniteDimensional K L]
    [IsCyclic (L ≃ₐ[K] L)] : ℕ :=
  (ArtinUnramified.normIntegerUnits K L).index * Module.finrank K L / ArtinUnramified.e_inf K L
