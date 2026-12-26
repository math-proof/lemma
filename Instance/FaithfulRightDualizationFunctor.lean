module
public import Theorem.v1.Atlas.TensorCategories.code.TensorExact
@[expose] public section


namespace CategoryTheory

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- The right dualization functor `Cᵒᵖ ⥤ C` is faithful, as the right adjoint mate is injective. -/
instance rightDualizationFunctor_faithful :
    (rightDualizationFunctor (C := C)).Faithful where
  map_injective {X Y f₁ f₂} h := by
    apply Quiver.Hom.unop_inj
    apply (rightAdjointMateEquiv Y.unop X.unop).injective
    simp only [rightAdjointMateEquiv_apply]
    exact h

end

end CategoryTheory
