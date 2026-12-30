module
public import Mathlib.Geometry.Manifold.Instances.Real
@[expose] public section


namespace MathlibExt.Geometry.Manifold.CollarNeighborhoodWanted

abbrev collarLowerHalf : Set (Set.Ico (-2 : ℝ) 1) :=
  {s | s.val ≤ (1 / 2 : ℝ)}

end MathlibExt.Geometry.Manifold.CollarNeighborhoodWanted
