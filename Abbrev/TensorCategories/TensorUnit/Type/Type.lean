module
public import Def.v1.Atlas.TensorCategories.code.PivotalSpherical.Part2
@[expose] public section
open CategoryTheory MonoidalCategory Category Limits


namespace TensorCategories

/-- Alias for `pivotalDimension`: the left quantum dimension of `V`. -/
noncomputable abbrev leftQuantumDim (C : Type u) [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C] (V : C) : MonoidalCategory.tensorUnit C ⟶ MonoidalCategory.tensorUnit C :=
  pivotalDimension C V

/-- Alias for `pivotalDimension`: the categorical dimension of `V`. -/
noncomputable abbrev categoricalDimension (C : Type u) [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C] (V : C) : MonoidalCategory.tensorUnit C ⟶ MonoidalCategory.tensorUnit C :=
  pivotalDimension C V

end TensorCategories
