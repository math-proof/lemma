module
public import Instance.NormedAddCommGroup.SubtypeMp
@[expose] public section


namespace FunctionalAnalysis.LocalReflexivityWanted

section

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Normed space structure on a submodule of the bidual. -/
noncomputable instance plrNS_Mp {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (Mp : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E))) : NormedSpace 𝕜 ↥Mp :=
  @Submodule.normedSpace 𝕜 𝕜 _ _ _
    (StrongDual 𝕜 (StrongDual 𝕜 E)) _ _ _ _ Mp

end

end FunctionalAnalysis.LocalReflexivityWanted
