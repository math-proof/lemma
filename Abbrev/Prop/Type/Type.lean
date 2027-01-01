module
public import Class.v1.Atlas.TensorCategories.code.TensorCategoryDef
public import Class.TensorCategories.MultiringCategory.Type.Field.Type.Category.Preadditive.Linear.Abelian.MonoidalCategory.MonoidalPreadditive.MonoidalLinear
public import Class.TensorCategories.RingCategory.Type.Field.Type.Category.Preadditive.Linear.Abelian.MonoidalCategory.MonoidalPreadditive.MonoidalLinear
@[expose] public section
open CategoryTheory MonoidalCategory Limits


/-- Definition 1.12.1 alias (snake-case, top-level): a locally finite `k`-linear abelian category. -/
abbrev def_1_12_1_locally_finite_category.{v, u, u_1} (k : Type u_1) [Field k] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [Abelian C] :=
  TensorCategories.LocallyFiniteCategory k C

/-- Definition 1.13.3 alias (snake-case, top-level): a multiring category. -/
abbrev def_1_13_3_multiring_category.{v, u, u_1} (k : Type u_1) [Field k] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [Abelian C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] :=
  TensorCategories.MultiringCategory k C

/-- Definition 1.13.3 alias (snake-case, top-level): a ring category. -/
abbrev def_1_13_3_ring_category.{v, u, u_1} (k : Type u_1) [Field k] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [Abelian C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] :=
  TensorCategories.RingCategory k C
