module
public import Class.TensorCategories.MultitensorCategory.Type.Field.Type.Category.Preadditive.Linear.Abelian.MonoidalCategory.MonoidalPreadditive.MonoidalLinear.RigidCategory
public import Class.TensorCategories.TensorCategory.Type.Field.Type.Category.Preadditive.Linear.Abelian.MonoidalCategory.MonoidalPreadditive.MonoidalLinear.RigidCategory
public import Class.TensorCategories.MultifusionCategory.Type.Field.Type.Category.Preadditive.Linear.Abelian.MonoidalCategory.MonoidalPreadditive.MonoidalLinear.RigidCategory
public import Class.TensorCategories.FusionCategory.Type.Field.Type.Category.Preadditive.Linear.Abelian.MonoidalCategory.MonoidalPreadditive.MonoidalLinear.RigidCategory
@[expose] public section
open CategoryTheory MonoidalCategory Limits


namespace TensorCategories

/-- Definition 1.12.3 alias: a multitensor category. -/
abbrev Definition_1_12_3_MultitensorCategory.{v, u, u_1} (k : Type u_1) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [Abelian C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] : Prop :=
  MultitensorCategory k C

/-- Definition 1.12.3 alias: a tensor category. -/
abbrev Definition_1_12_3_TensorCategory.{v, u, u_1} (k : Type u_1) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [Abelian C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] : Prop :=
  TensorCategory k C

/-- Definition 1.12.3 alias: a multifusion category. -/
abbrev Definition_1_12_3_MultifusionCategory.{v, u, u_1} (k : Type u_1) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [Abelian C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] : Prop :=
  MultifusionCategory k C

/-- Definition 1.12.3 alias: a fusion category. -/
abbrev Definition_1_12_3_FusionCategory.{v, u, u_1} (k : Type u_1) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [Abelian C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] : Prop :=
  FusionCategory k C

/-- Definition 1.12.3 alias (snake-case): a multitensor category. -/
abbrev def_1_12_3_multitensor.{v, u, u_1} (k : Type u_1) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [Abelian C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] : Prop :=
  MultitensorCategory k C

/-- Definition 1.12.3 alias (snake-case): a tensor category. -/
abbrev def_1_12_3_tensor.{v, u, u_1} (k : Type u_1) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [Abelian C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] : Prop :=
  TensorCategory k C

/-- Definition 1.12.3 alias: default multitensor category Prop. -/
abbrev def_1_12_3.{v, u, u_1} (k : Type u_1) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [Abelian C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] : Prop :=
  MultitensorCategory k C

end TensorCategories
