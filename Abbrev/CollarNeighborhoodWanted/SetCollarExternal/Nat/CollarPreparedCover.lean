module
public import Structure.Geometry.Manifold.CollarNeighborhood.Part2
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Topology.PartitionOfUnity
public import Theorem.Geometry.Manifold.CollarNeighborhood.Part31
public import Abbrev.CollarNeighborhoodWanted.SetProdCarrier_IcoNeg21.Nat.CollarPreparedCover
@[expose] public section


namespace MathlibExt.Geometry.Manifold.CollarNeighborhoodWanted

open Filter Function Manifold Set WithLp in
abbrev collarChartRange
    {X : Type*} [TopologicalSpace X] {A : Set X}
    (g : collarPreparedCover X A) (k : ℕ) : Set (collarExternal X A) :=
  range (collarExtendedChart (g.data k))

abbrev collarPushTube
    {X : Type*} [TopologicalSpace X] {A : Set X}
    (g : collarPreparedCover X A) (k : ℕ) : Set (collarExternal X A) :=
  collarExtendedChart (g.data k) '' collarChartTubeDomain g k

abbrev collarStage
    {X : Type*} [TopologicalSpace X] {A : Set X}
    (g : collarPreparedCover X A) (m : ℕ) : Set (collarExternal X A) :=
  {y | y.val.2 = 0 ∨ ∃ ha : y.val.1 ∈ A,
    -collarPartialWeight g m (⟨y.val.1, ha⟩ : A) ≤ y.val.2}

end MathlibExt.Geometry.Manifold.CollarNeighborhoodWanted
