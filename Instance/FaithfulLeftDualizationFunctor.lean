module
public import Theorem.v1.Atlas.TensorCategories.code.TensorExact.Part2
@[expose] public section


namespace CategoryTheory

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- The left dualization functor `Cᵒᵖ ⥤ C` is faithful, as the left adjoint mate is injective. -/
instance leftDualizationFunctor_faithful :
    (leftDualizationFunctor (C := C)).Faithful where
  map_injective {X Y f₁ f₂} h := by
    apply Quiver.Hom.unop_inj
    apply (leftAdjointMateEquiv Y.unop X.unop).injective
    simp only [leftAdjointMateEquiv_apply]
    exact h

end

end CategoryTheory
