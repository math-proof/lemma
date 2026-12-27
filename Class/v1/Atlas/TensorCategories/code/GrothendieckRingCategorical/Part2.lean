module


/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckRingCategorical.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

public import Abbrev.v1.Atlas.TensorCategories.code.TensorCategoryDef.Part3
public import Class.v1.Atlas.TensorCategories.code.GrothendieckRingCategorical
public import Class.FusionCategoryBridge.CategoricalMultitensorData.Type.Field.Type.Category.Preadditive.Linear.MonoidalCategory.MonoidalPreadditive
public section
open CategoryTheory MonoidalCategory Limits Finset
open TensorCategories

universe v u

namespace FusionCategoryBridge

open CategoricalFusionData

variable {κ : Type*} [Field κ] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear κ C] [Abelian C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear κ C]
  [RigidCategory C]

variable [cfd : CategoricalFusionData κ C]

end FusionCategoryBridge
