module
public import Mathlib.NumberTheory.NumberField.Basic
@[expose] public section


namespace ArtinUnramified

open NumberField in
noncomputable def normImageUnits (K L : Type*) [Field K] [Field L] [Algebra K L] :
    Subgroup (𝓞 K)ˣ :=
  Subgroup.comap (Units.map (algebraMap (𝓞 K) K).toMonoidHom)
    (MonoidHom.range (Units.map (Algebra.norm K : L →* K)))

open NumberField in
noncomputable def normIntegerUnits (K L : Type*) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] : Subgroup (𝓞 K)ˣ :=
  Subgroup.comap (Units.map (algebraMap (𝓞 K) K).toMonoidHom)
    (MonoidHom.range (Units.map ((Algebra.norm K).comp (algebraMap (𝓞 L) L).toMonoidHom)))

end ArtinUnramified
