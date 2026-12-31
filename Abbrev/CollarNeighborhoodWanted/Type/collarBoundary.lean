module
public import Mathlib.Geometry.Manifold.Instances.Real
@[expose] public section
open scoped ContDiff Manifold Topology


namespace MathlibExt.Geometry.Manifold.CollarNeighborhoodWanted

abbrev collarBoundary
    {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] :=
  ↥(ModelWithCorners.boundary (I := 𝓡∂ n) M)

end MathlibExt.Geometry.Manifold.CollarNeighborhoodWanted
