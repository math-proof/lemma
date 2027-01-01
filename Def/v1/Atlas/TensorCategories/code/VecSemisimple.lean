/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/VecSemisimple.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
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
public import Theorem.v1.Atlas.TensorCategories.code.VecSemisimple

@[expose] public section

set_option maxHeartbeats 400000

open CategoryTheory MonoidalCategory Limits Module

universe u


noncomputable section

namespace VecSemisimple

variable (k : Type u) [Field k]

/-- Every simple object `X` in `FGModuleCat k` is isomorphic to the ground field `k`,
since a nonzero vector spans a one-dimensional subspace which then forces an iso. -/
def simple_iso_of_k (X : FGModuleCat.{u} k) [Simple X] :
    X ≅ FGModuleCat.of k k := by
  haveI hnt : Nontrivial X := nontrivial_of_not_isZero k X (Simple.not_isZero X)
  let v : X := (exists_ne (0 : X)).choose
  have hv : v ≠ 0 := (exists_ne (0 : X)).choose_spec
  let f : FGModuleCat.of k k ⟶ X :=
    FGModuleCat.ofHom (LinearMap.toSpanSingleton k (↑X) v)
  have hf_mono : Mono f := mono_ofHom_toSpanSingleton k X v hv
  have hf_ne : f ≠ 0 := ofHom_toSpanSingleton_ne_zero k X v hv
  have hf_iso : IsIso f := (Simple.mono_isIso_iff_nonzero f).mpr hf_ne
  exact (asIso f).symm

/-- The additive map sending a `k`-linear map `X →ₗ[k] Y` to its packaging as
a morphism `X ⟶ Y` in `FGModuleCat k`. -/
def ofHomAddHom (X Y : FGModuleCat.{u} k) : (↑X →ₗ[k] ↑Y) →+ (X ⟶ Y) where
  toFun := FGModuleCat.ofHom
  map_zero' := rfl
  map_add' _ _ := rfl

end VecSemisimple
end
