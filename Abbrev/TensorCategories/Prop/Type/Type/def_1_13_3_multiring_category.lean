module
public import Class.TensorCategories.MultiringCategory.Type.Field.Type.Category.Preadditive.Linear.Abelian.MonoidalCategory.MonoidalPreadditive.MonoidalLinear
@[expose] public section
open CategoryTheory MonoidalCategory Limits


namespace TensorCategories

/-- Definition 1.13.3 alias (snake-case): a multiring category. -/
abbrev def_1_13_3_multiring_category.{v, u, u_1} (k : Type u_1) [Field k] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [Abelian C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] :=
  MultiringCategory k C

end TensorCategories
