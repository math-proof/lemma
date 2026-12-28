module
public import Def.v1.Atlas.NumberTheoryI.code.ArtinUnramified.Part11
@[expose] public section
open NumberField in


noncomputable def ArtinUnramified.algebraMapToFixed
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] [FiniteDimensional K L] :
    (𝓞 K)ˣ →* ArtinUnramified.unitsFixed K L :=
  { toFun := fun v => ⟨Units.map (algebraMap (𝓞 K) (𝓞 L)).toMonoidHom v, fun σ => by
      apply Units.val_injective
      show (galRestrict (𝓞 K) K L (𝓞 L) σ) ((algebraMap (𝓞 K) (𝓞 L)) (v : 𝓞 K)) =
           (algebraMap (𝓞 K) (𝓞 L)) (v : 𝓞 K)
      exact (galRestrict (𝓞 K) K L (𝓞 L) σ).commutes (v : 𝓞 K)⟩
    map_one' := by ext; simp
    map_mul' := fun v w => by ext; simp }
