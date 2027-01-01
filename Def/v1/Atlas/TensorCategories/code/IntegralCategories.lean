/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/IntegralCategories.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Def.v1.Atlas.TensorCategories.code.FrobeniusPerron.Part6
public import Theorem.Category.Atlas.v1.TensorCategories.code.FrobeniusPerron
public import Theorem.Category.Atlas.v1.TensorCategories.code.GrothendieckRingCategorical
public import Lemma.Category.Atlas.v1.TensorCategories.code.TensorCategoryDef
public import Def.v1.Atlas.TensorCategories.code.GrothendieckRingCategorical.Part4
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

@[expose] public section

open CategoryTheory MonoidalCategory
open TensorCategories

universe v u


namespace FusionRing

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

variable {R : FusionRing ι}

namespace FPdimData

variable (fpd : R.FPdimData)

/-- A Frobenius-Perron dimension datum on a fusion ring is integral if every basis element
has integer Frobenius-Perron dimension. -/
def IsIntegral : Prop :=
  ∀ i : ι, ∃ n : ℤ, fpd.d i = (n : ℝ)

end FPdimData

end FusionRing

/-- A tensor category (equipped with `CategoricalFusionData`) is called integral if its
associated Frobenius-Perron dimension datum on the Grothendieck fusion ring is integral. -/
def IsIntegralTensorCategory
    {κ : Type*} [Field κ] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear κ C] [Abelian C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear κ C]
    [RigidCategory C]
    [cfd : CategoricalFusionData κ C]
    (fpd : (CategoricalFusionData.toFusionRing (κ := κ) (C := C)).FPdimData) : Prop :=
  fpd.IsIntegral

#check @FusionRing.FPdimData.IsIntegral
#check @IsIntegralTensorCategory

