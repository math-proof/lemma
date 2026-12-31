module
public import Def.Geometry.Manifold.CollarNeighborhood.Part3
@[expose] public section
open scoped ContDiff Manifold Topology


namespace MathlibExt.Geometry.Manifold.CollarNeighborhoodWanted

abbrev collarLocalDomain
    {n : ℕ} [NeZero n]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    [IsManifold (𝓡∂ n) (⊤ : ℕ∞) M]
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace n))
    (he : e ∈ atlas (EuclideanHalfSpace n) M) (r : ℝ) :=
  collarBoundaryParamMap e he r ⁻¹' collarChartDomain e r

end MathlibExt.Geometry.Manifold.CollarNeighborhoodWanted
