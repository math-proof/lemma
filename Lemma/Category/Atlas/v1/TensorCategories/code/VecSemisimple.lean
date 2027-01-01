module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Simple
public import Mathlib.CategoryTheory.Preadditive.Schur
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Abbrev.v1.Atlas.TensorCategories.code.TensorCategoryDef
public import Def.v1.Atlas.TensorCategories.code.TensorExact.Part3
public import Class.TensorCategories.MultitensorCategory.Type.Field.Type.Category.Preadditive.Linear.Abelian.MonoidalCategory.MonoidalPreadditive.MonoidalLinear.RigidCategory
public import Class.TensorCategories.TensorCategory.Type.Field.Type.Category.Preadditive.Linear.Abelian.MonoidalCategory.MonoidalPreadditive.MonoidalLinear.RigidCategory
public import Abbrev.TensorCategories.Prop.Type.Type.Definition_1_13_3_MultiringCategory
public import Abbrev.TensorCategories.Prop.Type.Type.Definition_1_13_3_RingCategory
public import Abbrev.TensorCategories.Prop.Type.Type.def_1_13_3_multiring_category
public import Abbrev.TensorCategories.Prop.Type.Type.def_1_13_3_ring_category
public import Class.TensorCategories.IsSemisimpleCategory.Type.Category.Preadditive.HasZeroMorphisms
public import Class.TensorCategories.HasFinitelyManySimples.Type.Category.HasZeroMorphisms
public import Abbrev.TensorCategories.Prop.Type.Type
public import Abbrev.Prop.Type.Type
public import Lemma.Category.Atlas.v1.TensorCategories.code.TensorCategoryDef
public import Lemma.Category.Atlas.v1.TensorCategories.code.VecInstances
public import Theorem.v1.Atlas.TensorCategories.code.VecInstances.Part2
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import Instance.RigidCategory.Vec
public import Instance.LeftRigidCategory.Vec
public import Instance.LocallyFiniteCategory.Type.Vec
public import Instance.MultitensorCategory.Type.Vec
public import Instance.TensorCategory.Type.Vec
public import Abbrev.VecInstances.SimeqEndTensorUnitMonoidalCategoryStructFGModuleCat.Type
public import Def.v1.Atlas.TensorCategories.code.VecSemisimple
public import Instance.HasFinitelyManySimples.FGModuleCat
open CategoryTheory MonoidalCategory Limits Module VecSemisimple
public section


/--
[nontrivial_of_not_isZero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/VecSemisimple.lean)
-/
@[path]
private lemma nontrivial_of_not_isZero_eq
  {k : Type u}
  [Field k]
  {X : FGModuleCat.{u} k}
-- given
  (h : ¬ IsZero X) :
-- imply
  Nontrivial X := by
-- proof
  apply VecSemisimple.nontrivial_of_not_isZero k X h

/--
[ofHom_toSpanSingleton_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/VecSemisimple.lean)
-/
@[path]
private lemma ofHom_toSpanSingleton_ne_zero_eq
  {k : Type u}
  [Field k]
  {X : FGModuleCat.{u} k}
  {v : X}
-- given
  (hv : v ≠ 0) :
-- imply
  FGModuleCat.ofHom (LinearMap.toSpanSingleton k (↑X) v) ≠ (0 : FGModuleCat.of k k ⟶ X) := by
-- proof
  apply VecSemisimple.ofHom_toSpanSingleton_ne_zero k X v hv

/--
[mono_ofHom_toSpanSingleton](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/VecSemisimple.lean)
-/
@[path]
private lemma mono_ofHom_toSpanSingleton_eq
  {k : Type u}
  [Field k]
  {X : FGModuleCat.{u} k}
  {v : X}
-- given
  (hv : v ≠ 0) :
-- imply
  Mono (FGModuleCat.ofHom (LinearMap.toSpanSingleton k (↑X) v) : FGModuleCat.of k k ⟶ X) := by
-- proof
  apply VecSemisimple.mono_ofHom_toSpanSingleton k X v hv


-- created on 2026-10-23
