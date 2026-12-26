module
public import Class.v1.Atlas.TensorCategories.code.FiniteTensorCategory.Part5
@[expose] public section


namespace CategoryTheory

section

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [FiniteTensorCategory k C]
variable {C : Type u} [Category.{v} C]

open Limits in
open MonoidalCategory in
/-- In a rigid monoidal category, the tensor product preserves projectives on both
sides via the appropriate adjunctions. -/
noncomputable instance (priority := 100) hasTensorProjectiveProperty_of_rigid
    (C : Type u) [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C]
    [RigidCategory C] :
    HasTensorProjectiveProperty C where
  tensor_projective_right P X := by
    intro
    exact (tensorPreservesProjective_of_rigid C).tensor_projective P X
  tensor_projective_left X P := by
    intro

    have adj := tensorLeftAdjunction (ᘁX) X

    have adj2 := tensorLeftAdjunction (ᘁ(ᘁX : C)) (ᘁX : C)
    haveI : (tensorLeft (ᘁX : C)).PreservesEpimorphisms :=
      Functor.preservesEpimorphisms_of_adjunction adj2
    exact adj.map_projective P inferInstance

end

end CategoryTheory
