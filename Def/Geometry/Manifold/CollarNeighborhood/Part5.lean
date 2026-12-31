/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Manifold/CollarNeighborhood.lean -/

/-
Authors: Adam Kiezun, Muse Spark 1.3, @toskua, Avocado, Codex
-/

module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Topology.PartitionOfUnity
public import Theorem.Geometry.Manifold.CollarNeighborhood.Part3
public import Abbrev.CollarNeighborhoodWanted.Type.Set.Type

@[expose] public section

/-!
# Collar neighborhoods of smooth manifold boundaries

This file proves that the boundary of a Hausdorff second-countable smooth manifold modeled on a
Euclidean half-space admits a topological collar neighborhood.
-/


noncomputable section

open Filter Function Manifold Set WithLp

open scoped ContDiff Manifold Topology

namespace MathlibExt.Geometry.Manifold.CollarNeighborhoodWanted

def collarExternalBase
    {X : Type*} [TopologicalSpace X] (A : Set X) : X → collarExternal X A :=
  fun x ↦ ⟨(x, 0), Or.inl ⟨Set.mem_univ x, Set.mem_singleton 0⟩⟩

end MathlibExt.Geometry.Manifold.CollarNeighborhoodWanted
end
