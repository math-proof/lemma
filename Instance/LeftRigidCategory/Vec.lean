module
public import Abbrev.v1.Atlas.TensorCategories.code.VecInstances
@[expose] public section
open CategoryTheory MonoidalCategory Limits


namespace VecInstances

section

variable (k : Type u) [Field k]

noncomputable instance : LeftRigidCategory (Vec k) := BraidedCategory.leftRigidCategoryOfRightRigidCategory

end

end VecInstances
