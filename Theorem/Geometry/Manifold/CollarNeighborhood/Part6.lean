module
import all Def.Geometry.Manifold.CollarNeighborhood.Part6
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Topology.PartitionOfUnity
public import Def.Geometry.Manifold.CollarNeighborhood.Part6
public import Abbrev.CollarNeighborhoodWanted.SetCollarExternal.Set.Type


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Manifold/CollarNeighborhood.lean -/
/-
Authors: Adam Kiezun, Muse Spark 1.3, @toskua, Avocado, Codex
-/
/-!
# Collar neighborhoods of smooth manifold boundaries

This file proves that the boundary of a Hausdorff second-countable smooth manifold modeled on a
Euclidean half-space admits a topological collar neighborhood.
-/
noncomputable section

open Filter Function Manifold Set WithLp

open scoped ContDiff Manifold Topology

namespace MathlibExt.Geometry.Manifold.CollarNeighborhoodWanted

theorem collarExternalNegativeMap_range
    {X : Type*} [TopologicalSpace X] {A : Set X} :
    range (collarExternalNegativeMap A) = collarExternalNegative X A := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact z.2.property.2
  · intro hy
    have ha : y.val.1 ∈ A := collarExternal_fst_mem_of_snd_lt y hy
    have hlow : -2 ≤ y.val.2 := by
      rcases y.property with hy0 | hyA
      · have hz : y.val.2 = 0 := hy0.2
        rw [hz]
        norm_num
      · exact hyA.2.1
    refine ⟨(⟨y.val.1, ha⟩, ⟨y.val.2, hlow, hy⟩), ?_⟩
    apply Subtype.ext
    rfl

theorem collarExternalNegativeMap_isOpenEmbedding
    {X : Type*} [TopologicalSpace X] {A : Set X} :
    Topology.IsOpenEmbedding (collarExternalNegativeMap A) := by
  refine ⟨?_, ?_⟩
  · have hc : Continuous (collarExternalNegativeMap A) :=
      Continuous.subtype_mk
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)) _
    apply Topology.IsEmbedding.of_comp hc continuous_subtype_val
    change Topology.IsEmbedding
      (Prod.map (Subtype.val : A → X) (Subtype.val : Set.Ico (-2 : ℝ) 0 → ℝ))
    exact Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.subtypeVal
  rw [collarExternalNegativeMap_range (X := X) (A := A)]
  exact isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const

end MathlibExt.Geometry.Manifold.CollarNeighborhoodWanted
end
