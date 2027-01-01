/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckRingCategorical.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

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
public import Class.v1.Atlas.TensorCategories.code.GrothendieckRingCategorical
public import Class.FusionCategoryBridge.CategoricalMultitensorData.Type.Field.Type.Category.Preadditive.Linear.MonoidalCategory.MonoidalPreadditive
public import Structure.v1.Atlas.TensorCategories.code.GrothendieckRingCategorical

@[expose] public section
open CategoryTheory MonoidalCategory Limits Finset
open TensorCategories

universe v u


namespace FusionCategoryBridge

open CategoricalFusionData FusionRing

variable {κ : Type*} [Field κ] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear κ C] [Abelian C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear κ C]
  [RigidCategory C]

variable [cfd : CategoricalFusionData κ C]

namespace CategoricalMultitensorData

variable {κ : Type*} [Field κ] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear κ C]
  [MonoidalCategory C] [MonoidalPreadditive C]

variable [cmd : CategoricalMultitensorData κ C]

instance : Fintype cmd.ι := cmd.ι_fintype
instance : DecidableEq cmd.ι := cmd.ι_deceq

/-- Extract a BasedRing from CategoricalMultitensorData, realising the Grothendieck
based ring of a multitensor category. -/
def toBasedRing : BasedRing cmd.ι where
  N := cmd.N
  I₀ := cmd.I₀
  star := cmd.star
  star_star := cmd.star_star
  assoc := cmd.N_assoc
  sum_I₀_mul_left := cmd.N_sum_I₀_mul_left
  sum_I₀_mul_right := cmd.N_sum_I₀_mul_right
  duality_trace := cmd.N_duality_trace
  star_anti := cmd.N_star_anti

end CategoricalMultitensorData
end FusionCategoryBridge
