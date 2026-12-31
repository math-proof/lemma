module
public import Mathlib.Geometry.Manifold.Instances.Real
@[expose] public section


namespace MathlibExt.Geometry.Manifold.CollarNeighborhoodWanted

abbrev collarExternal (X : Type*) [TopologicalSpace X] (A : Set X) :=
  ↥((Set.univ ×ˢ ({0} : Set ℝ)) ∪ (A ×ˢ Set.Icc (-2 : ℝ) 0))

end MathlibExt.Geometry.Manifold.CollarNeighborhoodWanted
