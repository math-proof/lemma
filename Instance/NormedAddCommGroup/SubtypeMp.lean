module
public import Mathlib.Analysis.Normed.Module.DoubleDual
@[expose] public section


namespace FunctionalAnalysis.LocalReflexivityWanted

section

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Normed group structure on a submodule of the bidual. Stated with ground `R M`
so that typeclass resolution unifies first-order (the generic submodule instances
leave `↥?p` stuck). -/
noncomputable instance plrNACG_Mp {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (Mp : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E))) :
    NormedAddCommGroup ↥Mp :=
  @Submodule.normedAddCommGroup 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E)) _ _ _ Mp

end

end FunctionalAnalysis.LocalReflexivityWanted
