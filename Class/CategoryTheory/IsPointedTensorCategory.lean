module
public import Def.v1.Atlas.TensorCategories.code.SemisimpleMultitensor.Part6
public import Def.v1.Atlas.TensorCategories.code.ChevalleyProperty
@[expose] public section
open CategoryTheory MonoidalCategory CategoryTheory.Limits


namespace CategoryTheory

universe v u
variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C]
/-- A monoidal category is pointed in this Atlas formulation if every simple object has a
tensor inverse, i.e. is invertible. -/
class IsPointedTensorCategory : Prop where
  simple_has_inverse : ∀ (X : C) [Simple X],
    ∃ (Y : C), Nonempty (X ⊗ Y ≅ 𝟙_ C) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ C)

end CategoryTheory
