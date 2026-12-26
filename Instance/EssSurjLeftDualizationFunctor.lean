module
public import Def.v1.Atlas.TensorCategories.code.TensorExact
@[expose] public section
open CategoryTheory MonoidalCategory Limits Opposite


namespace CategoryTheory

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- The left dualization functor `Cᵒᵖ ⥤ C` is essentially surjective: every `Z` is `ᘁ(Zᘁ)`. -/
instance leftDualizationFunctor_essSurj :
    (leftDualizationFunctor (C := C)).EssSurj where
  mem_essImage Z := by
    refine ⟨op (Zᘁ), ⟨?_⟩⟩
    change leftDualizationFunctor.obj (op (Zᘁ)) ≅ Z
    simp only [leftDualizationFunctor]


    exact leftDualIso (LeftRigidCategory.leftDual (Zᘁ)).exact hasLeftDualRightDual.exact

end

end CategoryTheory
