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
public import Def.v1.Atlas.TensorCategories.code.VecSemisimple
public import Instance.HasFinitelyManySimples.FGModuleCat
public import Lemma.Category.Atlas.v1.TensorCategories.code.VecSemisimple
public import Theorem.Category.Atlas.v1.TensorCategories.code.GrothendieckRingCategorical
public import Def.v1.Atlas.TensorCategories.code.GrothendieckRingCategorical.Part4
public import Def.v1.Atlas.TensorCategories.code.VecCategoricalFusionData
set_option maxHeartbeats 800000
open CategoryTheory MonoidalCategory Module TensorProduct


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/VecCategoricalFusionData.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
universe u


noncomputable section

namespace VecCategoricalFusionData

variable (k : Type u) [Field k]

/-- The dimension of `Hom(k, k ⊗ k)` over `k` (computed inside `FGModuleCat k`) is
one, reflecting the fact that `k ⊗ k ≅ k` is simple in `Vec`. -/
theorem vec_hom_finrank :
    finrank k (FGModuleCat.of k k ⟶ (FGModuleCat.of k k ⊗ FGModuleCat.of k k)) = 1 := by
  rw [(homLinearEquiv k (FGModuleCat.of k k) (FGModuleCat.of k k ⊗ FGModuleCat.of k k)).finrank_eq]
  show finrank k (k →ₗ[k] (k ⊗[k] k)) = 1
  rw [(LinearMap.ringLmapEquivSelf k k (k ⊗[k] k)).finrank_eq]
  rw [(TensorProduct.lid k k).finrank_eq]
  exact finrank_self k

end VecCategoricalFusionData
end
