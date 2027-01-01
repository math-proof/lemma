module
public import Theorem.v1.Atlas.TensorCategories.code.MacLaneCoherence
public import Theorem.Category.Atlas.v1.TensorCategories.code.MacLaneCoherence
public import Lemma.Category.Atlas.v1.TensorCategories.code.MacLaneStrictness
public import Theorem.Category.Atlas.v1.TensorCategories.code.InvertibleObjects
public import Lemma.Category.Atlas.v1.TensorCategories.code.TensorCategoryDef
public import Theorem.Category.Atlas.v1.TensorCategories.code.TensorExact
public import Theorem.Category.Atlas.v1.TensorCategories.code.GrothendieckRing
public import Mathlib.CategoryTheory.Monoidal.End
public import Mathlib.CategoryTheory.Monoidal.Skeleton
public import Mathlib.CategoryTheory.Monoidal.Transport
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Mathlib.CategoryTheory.Monoidal.Free.Coherence
public import Mathlib.CategoryTheory.Monoidal.Free.Basic
public import Abbrev.v1.Atlas.TensorCategories.code.MacLaneStrictness
public import Instance.MonoidalTensoringRight
public import Instance.v1.Atlas.TensorCategories.code.InvertibleObjects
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
public import Def.v1.Atlas.TensorCategories.code.TensorExact.Part3
public import Theorem.v1.Atlas.TensorCategories.code.GrothendieckRing.Part2
public import Abbrev.v1.Atlas.TensorCategories.code.FiniteAbelianCategoryDef
set_option maxHeartbeats 800000
open CategoryTheory MonoidalCategory


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/RigidAbelianDecomp.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-- Reference abbreviation for the definition of an invertible object in a
monoidal category. -/
abbrev IsInvertibleObject_def := @IsInvertibleObject

