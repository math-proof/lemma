module
public import Def.v1.Atlas.LieGroups.code.SmoothVectors
@[expose] public section


namespace PlancherelCompact

abbrev IsSmoothVector
    {G : Type*} [Group G] [TopologicalSpace G]
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG]
    (IG : ModelWithCorners ℝ EG HG) [ChartedSpace HG G] [LieGroup IG ⊤ G]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (π : ContinuousRep G F) (v : F) : Prop :=
  π.IsSmoothVector IG v

end PlancherelCompact
