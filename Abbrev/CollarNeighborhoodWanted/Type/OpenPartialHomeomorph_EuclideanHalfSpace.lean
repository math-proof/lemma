module
public import Abbrev.CollarNeighborhoodWanted.Type.collarBoundary
public import Abbrev.Geometry.Manifold.CollarNeighborhood
@[expose] public section


namespace MathlibExt.Geometry.Manifold.CollarNeighborhoodWanted

abbrev collarBoundaryChartSource
    {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M]
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace n)) :=
  {b : collarBoundary (n := n) (M := M) // b.val ∈ e.source}

abbrev collarBoundaryChartTarget
    {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace n)) :=
  {x : collarFace n // x.val ∈ e.target}

end MathlibExt.Geometry.Manifold.CollarNeighborhoodWanted
