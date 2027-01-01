/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/VecSphericalConcrete.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Def.v1.Atlas.TensorCategories.code.PivotalSpherical.Part3
public import Structure.TensorCategories.Proposition_1_37_1.All_GgGgEqLeftQuantumTrace.All_EqLeftQuantumTrace_Gg_Hom_AddLeftQuantumTraceS.All_GgEqLeftQuantumTraceS.All_EqLeftQuantumTraceS_Gg.All_EqRightQuantumTraceS_Gg
public import Structure.TensorCategories.Proposition_1_38_5_IsCharacter.All_GgEqPivotalDimensionS.All_EqPivotalDimension_Biprod.EqPivotalDimension_TensorUnit_Id
public import Class.TensorCategories.SphericalCategory
public import Structure.TensorCategories.Proposition_1_37_3.All_Eq_AddLeftQuantumTraceS.All_Eq_AddRightQuantumTraceS
public import Theorem.Category.Atlas.v1.TensorCategories.code.PivotalSpherical
public import Lemma.Category.Atlas.v1.TensorCategories.code.VecInstances
public import Lemma.Category.Atlas.v1.TensorCategories.code.VecDualMapBridge
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Simple
public import Mathlib.CategoryTheory.Preadditive.Schur
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Linear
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
public import Theorem.v1.Atlas.TensorCategories.code.VecDualMapBridge

@[expose] public section

open CategoryTheory MonoidalCategory Module Category

universe u


attribute [-instance] RigidCategory.toRightRigidCategory

set_option maxHeartbeats 800000


noncomputable section

variable (k : Type u) [Field k]

/-- The concrete left quantum trace of a morphism `a : V ⟶ (V*)*` in `FGModuleCat k`,
obtained by composing the coevaluation, whiskering by `a`, and the evaluation. -/
def vecLeftQuantumTrace {V : FGModuleCat.{u} k} (a : V ⟶ (Vᘁ)ᘁ) :
    𝟙_ (FGModuleCat.{u} k) ⟶ 𝟙_ (FGModuleCat.{u} k) :=
  η_ V (Vᘁ) ≫ (a ▷ Vᘁ) ≫ ε_ (Vᘁ) ((Vᘁ)ᘁ)

/-- The concrete pivotal dimension of `V` in `FGModuleCat k`, defined as the left
quantum trace of the canonical double-dual evaluation iso `V ≅ (V*)*`. -/
def vecPivotalDim (V : FGModuleCat.{u} k) :
    𝟙_ (FGModuleCat.{u} k) ⟶ 𝟙_ (FGModuleCat.{u} k) :=
  vecLeftQuantumTrace k ((Module.evalEquiv k V).toFGModuleCatIso.hom)

end
