module
public import Def.v1.Atlas.TensorCategories.code.DualCategory.Part6
@[expose] public section


namespace CategoryTheory.DualCatObj

section

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]
variable (M : Type u) [Category.{v} M] [LeftModuleCategory C M]
variable {C M}

/-- Monoidal category structure data on `DualCatObj C M`: tensor product is functor
composition, the unit is the identity module endofunctor, and the coherence
isomorphisms are the canonical ones. -/
instance dualMonoidalCategoryStruct : MonoidalCategoryStruct (DualCatObj C M) where
  tensorObj := compModuleFunctor
  whiskerLeft := dualWhiskerLeft
  whiskerRight := fun f G => dualWhiskerRight f G
  tensorUnit := idModuleFunctor
  associator := dualAssociator
  leftUnitor := dualLeftUnitor
  rightUnitor := dualRightUnitor

end

end CategoryTheory.DualCatObj
