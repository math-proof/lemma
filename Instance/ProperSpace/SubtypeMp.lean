module
public import Instance.NormedSpace.Type.SubtypeMp
@[expose] public section


namespace FunctionalAnalysis.LocalReflexivityWanted

section

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A finite-dimensional submodule of the bidual is a proper metric space. -/
noncomputable instance plrProper_Mp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E]
    (Mp : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E)))
    [FiniteDimensional 𝕜 ↥Mp] : ProperSpace ↥Mp :=
  FiniteDimensional.proper_rclike 𝕜 ↥Mp

end

end FunctionalAnalysis.LocalReflexivityWanted
