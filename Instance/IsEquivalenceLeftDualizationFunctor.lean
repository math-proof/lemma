module
public import Instance.FaithfulLeftDualizationFunctor
public import Instance.FullLeftDualizationFunctor
public import Instance.EssSurjLeftDualizationFunctor
@[expose] public section


namespace CategoryTheory

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- The left dualization functor `Cᵒᵖ ⥤ C` is an equivalence of categories. -/
noncomputable instance leftDualizationFunctor_isEquivalence :
    (leftDualizationFunctor (C := C)).IsEquivalence where

end

end CategoryTheory
