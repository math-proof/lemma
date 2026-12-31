module
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Topology.PartitionOfUnity
public import Theorem.Geometry.Manifold.CollarNeighborhood.Part20
@[expose] public section


namespace MathlibExt.Geometry.Manifold.CollarNeighborhoodWanted

abbrev collarPushParameters :=
  Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1

end MathlibExt.Geometry.Manifold.CollarNeighborhoodWanted


namespace MathlibExt.Geometry.Manifold.CollarNeighborhoodWanted

abbrev collarFiberInput :=
  collarPushParameters × Set.Ico (-2 : ℝ) 1

end MathlibExt.Geometry.Manifold.CollarNeighborhoodWanted
