module
public import Def.v1.Atlas.TensorCategories.code.GroupoidMultitensor
@[expose] public section


namespace GroupoidMultitensor

/-- The monoidal category of pair-groupoid-graded vector spaces on `X` is monoidally equivalent
to the matrix vector-space category of size `|X|`. -/
def componentSubcategoryGrading (G : FiniteGroupoidData) (x y : G.Obj) :=
  G.MorBetween x y

end GroupoidMultitensor
