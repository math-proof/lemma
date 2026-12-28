module
public import Instance.v1.Atlas.NumberTheoryI.code.ArtinUnramified
@[expose] public section


namespace ArtinUnramified

open NumberField in
noncomputable def classGroupFixed (K L : Type*) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] [FiniteDimensional K L] :
    Subgroup (ClassGroup (𝓞 L)) :=
  FixedPoints.subgroup (L ≃ₐ[K] L) (ClassGroup (𝓞 L))

end ArtinUnramified
