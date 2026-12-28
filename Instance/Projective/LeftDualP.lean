module
public import Theorem.v1.Atlas.TensorCategories.code.ExactModuleCategory
@[expose] public section


namespace CategoryTheory.ExactModuleCategory

section

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {M : Type u₂} [Category.{v₂} M] [ExactModuleCategory C M]

/-- Instance form of `leftDualOfProjectiveIsProjective`. -/
instance leftDual_projective_inst
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RigidCategory C]
    (P : C) [Projective P] : Projective (ᘁP) :=
  leftDualOfProjectiveIsProjective P

end

end CategoryTheory.ExactModuleCategory
