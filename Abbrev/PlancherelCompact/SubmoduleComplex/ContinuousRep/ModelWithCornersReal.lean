module
public import Def.v1.Atlas.LieGroups.code.SmoothVectors
@[expose] public section


namespace PlancherelCompact

abbrev smoothVectors
    {G : Type*} [Group G] [TopologicalSpace G]
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG]
    (IG : ModelWithCorners ℝ EG HG) [ChartedSpace HG G] [LieGroup IG ⊤ G]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (π : ContinuousRep G F) : Submodule ℂ F :=
  π.smoothSubspace IG

end PlancherelCompact
