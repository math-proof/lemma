/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/DeligneTensorProductMonoidal.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Def.v1.Atlas.TensorCategories.code.DeligneTensorProduct.Part3
public import Theorem.Category.Atlas.v1.TensorCategories.code.DeligneTensorProduct
public import Lemma.Category.Atlas.v1.TensorCategories.code.TensorCategoryDef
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
set_option maxHeartbeats 400000

public section

/-! Proposition 1.46.3: if `C` and `D` are multitensor categories, then the Deligne
tensor product `C ⊠ D` carries a natural multitensor category structure (with
compatible monoidal, preadditive, linear and rigid structures). -/
/-! Proposition 1.46.3 (root-namespace alias): if `C` and `D` are multitensor categories
then their Deligne tensor product `C ⊠ D` inherits a multitensor category structure. -/


namespace Deligne

open TensorCategories

end Deligne

noncomputable section

open TensorProduct CategoryTheory

end
