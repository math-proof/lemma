module
public import Structure.Geometry.Manifold.CollarNeighborhood.Part2
@[expose] public section


namespace MathlibExt.Geometry.Manifold.CollarNeighborhoodWanted

abbrev collarChartSupport
    {X : Type*} [TopologicalSpace X] {A : Set X}
    (g : collarPreparedCover X A) (k : ℕ) : Set (g.data k).carrier :=
  Subtype.val ⁻¹' tsupport (g.weight k)

end MathlibExt.Geometry.Manifold.CollarNeighborhoodWanted
