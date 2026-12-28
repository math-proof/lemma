module
public import Def.v1.Atlas.TensorCategories.code.DualCategory.Part9
@[expose] public section


namespace CategoryTheory.DualCatObj

section

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]
variable (M : Type u) [Category.{v} M] [LeftModuleCategory C M]
variable {C M}

/-- Category structure on the double-dual category `DoubleDualObj C M`, with
`DoubleDualHom` as morphisms. -/
instance doubleDualCategoryInstance [inst : LeftModuleCategory (DualCatObj C M) M] :
    Category (DoubleDualObj C M) where
  Hom := DoubleDualHom
  id := DoubleDualHom.id
  comp := DoubleDualHom.comp
  id_comp f := DoubleDualHom.ext' (by ext x; simp [DoubleDualHom.comp, DoubleDualHom.id])
  comp_id f := DoubleDualHom.ext' (by ext x; simp [DoubleDualHom.comp, DoubleDualHom.id])
  assoc f g h := DoubleDualHom.ext' (by ext x; simp [DoubleDualHom.comp])

end

end CategoryTheory.DualCatObj
