module
public import Def.v1.Atlas.TensorCategories.code.BasicMonoidalDefs.Part2
@[expose] public section
open CategoryTheory


/-- Top-level alias for `def_1_1_3_monoidalOpposite`, namespaced for external use. -/
abbrev def_1_1_3 (C : Type u) [Category.{v} C] [MonoidalCategory C] : MonoidalCategory (MonoidalOpposite C) := TensorCategories.def_1_1_3_monoidalOpposite C
