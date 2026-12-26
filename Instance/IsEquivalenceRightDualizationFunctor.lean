module
public import Instance.FaithfulRightDualizationFunctor
public import Instance.FullRightDualizationFunctor
public import Instance.EssSurjRightDualizationFunctor
@[expose] public section


namespace CategoryTheory

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- The right dualization functor `Cᵒᵖ ⥤ C` is an equivalence of categories. -/
noncomputable instance rightDualizationFunctor_isEquivalence :
    (rightDualizationFunctor (C := C)).IsEquivalence where

end

end CategoryTheory
