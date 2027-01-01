/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/VecDualMapBridge.lean -/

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
public import Theorem.v1.Atlas.TensorCategories.code.VecInstances.Part2
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import Instance.RigidCategory.Vec
public import Instance.LeftRigidCategory.Vec
public import Instance.LocallyFiniteCategory.Type.Vec
public import Instance.MultitensorCategory.Type.Vec
public import Instance.TensorCategory.Type.Vec
public import Abbrev.VecInstances.SimeqEndTensorUnitMonoidalCategoryStructFGModuleCat.Type
public import Lemma.Category.Atlas.v1.TensorCategories.code.VecInstances
open CategoryTheory MonoidalCategory Module

public section

universe u


noncomputable section

variable (k : Type u) [Field k]

set_option maxHeartbeats 800000 in
/-- The right adjoint mate of a morphism `f : V ⟶ W` in `FGModuleCat k` coincides
with the linear dual map `f.dualMap` between the dual spaces. -/
lemma FGModuleCat.rightAdjointMate_hom_eq_dualMap {V W : FGModuleCat.{u} k}
    (f : V ⟶ W) :
    (rightAdjointMate f).hom.hom = f.hom.hom.dualMap := by
  apply LinearMap.ext; intro φ
  apply LinearMap.ext; intro v


  have key := rightAdjointMate_comp_evaluation f

  have key_eval := congrArg (fun g => g.hom.hom (φ ⊗ₜ[k] v)) key

  change (ε_ V Vᘁ).hom.hom (((rightAdjointMate f) ▷ V).hom.hom (φ ⊗ₜ[k] v)) =
         (ε_ W Wᘁ).hom.hom ((Wᘁ ◁ f).hom.hom (φ ⊗ₜ[k] v)) at key_eval

  rw [show ((rightAdjointMate f) ▷ V).hom.hom (φ ⊗ₜ[k] v) =
      (rightAdjointMate f).hom.hom φ ⊗ₜ[k] v from
      ModuleCat.MonoidalCategory.whiskerRight_apply _ _ φ v] at key_eval

  rw [show (Wᘁ ◁ f).hom.hom (φ ⊗ₜ[k] v) =
      φ ⊗ₜ[k] f.hom.hom v from
      ModuleCat.MonoidalCategory.whiskerLeft_apply _ _ φ v] at key_eval

  change (contractLeft k V) ((rightAdjointMate f).hom.hom φ ⊗ₜ[k] v) =
         (contractLeft k W) (φ ⊗ₜ[k] f.hom.hom v) at key_eval

  exact key_eval

end
