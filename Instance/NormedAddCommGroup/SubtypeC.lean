module
public import Instance.NormedAddCommGroup.SubtypeMp
@[expose] public section


namespace FunctionalAnalysis.LocalReflexivityWanted

section

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Normed group structure on a complement submodule. -/
noncomputable instance plrNACG_C {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (Mp : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E)))
    (C : Submodule 𝕜 ↥Mp) : NormedAddCommGroup ↥C :=
  @Submodule.normedAddCommGroup 𝕜 ↥Mp _ _ _ C

end

end FunctionalAnalysis.LocalReflexivityWanted
