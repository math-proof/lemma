module
public import Def.Geometry.Manifold.CollarNeighborhood
@[expose] public section


namespace MathlibExt.Geometry.Manifold.CollarNeighborhoodWanted

abbrev collarChartDomain {n : ℕ} {M : Type*} [TopologicalSpace M] [NeZero n]
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace n)) (r : ℝ) :=
  collarModelMap n r ⁻¹' e.target

end MathlibExt.Geometry.Manifold.CollarNeighborhoodWanted
