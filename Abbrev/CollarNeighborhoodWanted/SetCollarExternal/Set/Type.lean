module
public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Topology.PartitionOfUnity
public import Theorem.Geometry.Manifold.CollarNeighborhood.Part3
public import Abbrev.CollarNeighborhoodWanted.Type.Set.Type
@[expose] public section


namespace MathlibExt.Geometry.Manifold.CollarNeighborhoodWanted

abbrev collarExternalInterior
    (X : Type*) [TopologicalSpace X] (A : Set X) : Set (collarExternal X A) :=
  {y | y.val.1 ∉ A}

abbrev collarExternalNegative
    (X : Type*) [TopologicalSpace X] (A : Set X) : Set (collarExternal X A) :=
  {y | y.val.2 < 0}

end MathlibExt.Geometry.Manifold.CollarNeighborhoodWanted
