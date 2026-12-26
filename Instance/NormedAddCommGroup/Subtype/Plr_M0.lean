module
public import Def.Analysis.NormedSpace.LocalReflexivity
public import Instance.NormedAddCommGroup.SubtypeMp
@[expose] public section


namespace FunctionalAnalysis.LocalReflexivityWanted

section

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Normed group structure on the `M₀` submodule. -/
noncomputable instance plrNACG_M0 {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (Mp : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E))) :
    NormedAddCommGroup ↥(plr_M0 Mp) :=
  @Submodule.normedAddCommGroup 𝕜 ↥Mp _ _ _ (plr_M0 Mp)

end

end FunctionalAnalysis.LocalReflexivityWanted
