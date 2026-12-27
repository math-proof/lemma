module
public import Mathlib.CategoryTheory.Monoidal.Rigid.Functor
@[expose] public section
open CategoryTheory MonoidalCategory Limits MonoidalOpposite Opposite


namespace TensorCategories

/-- Definition 1.10.11 (alias): a rigid monoidal category. -/
abbrev def_1_10_11 := @RigidCategory

end TensorCategories
