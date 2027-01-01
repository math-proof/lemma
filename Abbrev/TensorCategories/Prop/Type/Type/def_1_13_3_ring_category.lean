module
public import Class.TensorCategories.RingCategory.Type.Field.Type.Category.Preadditive.Linear.Abelian.MonoidalCategory.MonoidalPreadditive.MonoidalLinear
@[expose] public section
open CategoryTheory MonoidalCategory Limits


namespace TensorCategories

/-- Definition 1.13.3 alias (snake-case): a ring category. -/
abbrev def_1_13_3_ring_category.{v, u, u_1} (k : Type u_1) [Field k] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [Abelian C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] :=
  RingCategory k C

end TensorCategories
