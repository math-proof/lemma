module
public import Def.v1.Atlas.TensorCategories.code.TensorExact
@[expose] public section
open CategoryTheory MonoidalCategory Limits Opposite


namespace CategoryTheory

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- The right dualization functor `Cᵒᵖ ⥤ C` is essentially surjective: every `Z` is `(ᘁZ)ᘁ`. -/
instance rightDualizationFunctor_essSurj :
    (rightDualizationFunctor (C := C)).EssSurj where
  mem_essImage Z := by
    refine ⟨op (ᘁZ), ⟨?_⟩⟩
    change rightDualizationFunctor.obj (op (ᘁZ)) ≅ Z
    simp only [rightDualizationFunctor]


    exact rightDualIso (RightRigidCategory.rightDual (ᘁZ)).exact hasRightDualLeftDual.exact

end

end CategoryTheory
