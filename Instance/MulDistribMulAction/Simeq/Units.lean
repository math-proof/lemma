module
public import Def.v1.Atlas.NumberTheoryI.code.ArtinUnramified.Part10
@[expose] public section


namespace ArtinUnramified

open NumberField in
noncomputable instance galActsOnUnits (K L : Type*) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] [FiniteDimensional K L] :
    MulDistribMulAction (L ≃ₐ[K] L) (𝓞 L)ˣ :=
  MulDistribMulAction.compHom (𝓞 L)ˣ (galUnitsAutHom K L)

end ArtinUnramified
