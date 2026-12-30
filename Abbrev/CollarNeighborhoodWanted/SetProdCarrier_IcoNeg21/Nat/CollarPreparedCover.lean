module
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Topology.PartitionOfUnity
public import Theorem.Geometry.Manifold.CollarNeighborhood.Part30
public import Abbrev.CollarNeighborhoodWanted.SetCarrierData.Nat.CollarPreparedCover
@[expose] public section


namespace MathlibExt.Geometry.Manifold.CollarNeighborhoodWanted

abbrev collarChartTubeDomain
    {X : Type*} [TopologicalSpace X] {A : Set X}
    (g : collarPreparedCover X A) (k : ℕ) :
    Set ((g.data k).carrier × Set.Ico (-2 : ℝ) 1) :=
  collarChartSupport g k ×ˢ collarLowerHalf

end MathlibExt.Geometry.Manifold.CollarNeighborhoodWanted
