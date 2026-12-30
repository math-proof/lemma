module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.v1.Atlas.TensorCategories.code.TensorCategoryDef.Part3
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
