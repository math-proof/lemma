module
public import Class.v1.Atlas.TensorCategories.code.ExactModuleCategory.Part2
@[expose] public section


namespace CategoryTheory.ExactModuleCategory.QuasiFrobeniusProperty

section

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {M : Type u₂} [Category.{v₂} M] [ExactModuleCategory C M]
variable {A : Type*} [Category A] [QuasiFrobeniusProperty A]

/-- In a quasi-Frobenius category, every projective object is injective. -/
instance projective_injective (X : A) [Projective X] : Injective X :=
  projective_is_injective X

end

end CategoryTheory.ExactModuleCategory.QuasiFrobeniusProperty
