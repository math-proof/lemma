module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.LieGroups.code.GKModule.Part2
public import Def.v1.Atlas.LieGroups.code.GKModuleDefs.Part2
public import Structure.v1.Atlas.LieGroups.code.HarishChandraFunctor
public import Lemma.Submodule.EqContinuousLinearEquivOfBijective.of.Bijective
public import Def.v1.Atlas.LieGroups.code.Admissible.Part3
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.Normed.Module.Completion
public import Def.v1.Atlas.LieGroups.code.InfinitesimalEquivalenceCore.Part2
public import Structure.Globalization.Type.NormedAddCommGroup.InnerProductSpaceComplex.CompleteSpace_ToUniformSpaceInstNACG.ContinuousRep.IsUnitary.IsIrreducible.LinearMap_Complex.Injective.All_Eq.Function_Function.All_Eq_Lie_action_Ŵ.EqRange_KFiniteSubspace
public section


/--
[Globalization.ι_denseRange](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/InfinitesimalEquivalenceCore.lean)
-/
@[path]
private lemma Globalization.ι_denseRange
  [Group G]
  [TopologicalSpace G]
  [Group K]
  [LieRing 𝔤]
  [LieAlgebra ℂ 𝔤]
  [AddCommGroup V]
  [Module ℂ V]
  [LieRingModule 𝔤 V]
  [LieModule ℂ 𝔤 V]
  {K_sub : K →* G} [CompactSpace K_sub.range]
  {𝔨 : LieSubalgebra ℂ 𝔤}
  {Ad : K →* (𝔤 →ₗ[ℂ] 𝔤)}
  {M : GKModule 𝔤 K 𝔨 Ad V}
  {G_glob : Globalization G K_sub M} :
-- imply
  @DenseRange G_glob.Ŵ G_glob.instNACG.toUniformSpace.toTopologicalSpace V G_glob.ι := by
-- proof
  let _ := G_glob.instNACG
  let _ := G_glob.instIPS
  let _ := G_glob.instCS
  have hdense : Dense (ContinuousRep.kFiniteSubspace G_glob.π K_sub.range : Set G_glob.Ŵ) :=
    ContinuousRep.kFiniteSubspace_dense G_glob.π K_sub.range
  rwa [DenseRange, G_glob.kfin_image]


-- created on 2026-10-23
-- updated on 2026-11-30
