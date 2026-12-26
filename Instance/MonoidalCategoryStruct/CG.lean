module
public import Def.v1.Atlas.TensorCategories.code.GradedVec.Part2
public import Def.v1.Atlas.TensorCategories.code.GradedVec.Part3
public import Def.v1.Atlas.TensorCategories.code.GradedVec.Part4
@[expose] public section
open CategoryTheory


namespace CG

section

variable {G : Type u} [Monoid G] {A : Type v} [CommGroup A]
variable {ω : NormalizedGroupCocycle3 G A}

/-- Monoidal-category structure data on `CG G A ω`: tensor product,
unit, associator, and unitors as defined above. -/
instance monoidalCategoryStruct : MonoidalCategoryStruct (CG G A ω) where
  tensorObj := tensorObj'
  whiskerLeft X _ _ f := tensorHom' (𝟙 X) f
  whiskerRight f Y := tensorHom' f (𝟙 Y)
  tensorHom := tensorHom'
  tensorUnit := unit'
  associator := twistedAssociator'
  leftUnitor := leftUnitor'
  rightUnitor := rightUnitor'

end

end CG
