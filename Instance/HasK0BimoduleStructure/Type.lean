module
public import Class.v1.Atlas.TensorCategories.code.FiniteTensorCategory.Part10
@[expose] public section


namespace CategoryTheory

section

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [FiniteTensorCategory k C]
variable {C : Type u} [Category.{v} C]

open Limits in
/-- `HasTensorProjectiveProperty` implies the `K₀` bimodule structure. -/
instance (priority := 100) hasK0Bimodule_of_tensorProjective
    (C : Type u) [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C]
    [HasTensorProjectiveProperty C] : HasK0BimoduleStructure C where
  tensor_proj_in_K0_left := HasTensorProjectiveProperty.tensor_projective_right
  tensor_proj_in_K0_right := HasTensorProjectiveProperty.tensor_projective_left

end

end CategoryTheory
