module
public import Mathlib.CategoryTheory.Monoidal.Opposite
@[expose] public section
open CategoryTheory MonoidalCategory Category


namespace TensorCategories

/-- Originally named `Definition_1_1_3`. The monoidal opposite category `C^{op,⊗}` of a monoidal category. -/
abbrev Definition_1_1_3_MonoidalOpposite (C : Type*) := MonoidalOpposite C

end TensorCategories
