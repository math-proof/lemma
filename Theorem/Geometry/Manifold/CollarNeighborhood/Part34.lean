module
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Topology.PartitionOfUnity
public import Theorem.Geometry.Manifold.CollarNeighborhood.Part33
public import Abbrev.CollarNeighborhoodWanted.SetCollarExternal.Nat.CollarPreparedCover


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

theorem collarChartRange_isOpen
    {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsClosed A)
    (g : collarPreparedCover X A) (k : ℕ) : IsOpen (collarChartRange g k) :=
  (collarExtendedChart_isOpenEmbedding hA (g.data k)).isOpen_range

end MathlibExt.Geometry.Manifold.CollarNeighborhoodWanted
end
