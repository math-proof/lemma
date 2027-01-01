/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/VecInstances.lean -/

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
public import Instance.v1.Atlas.TensorCategories.code.VecInstances

@[expose] public section
set_option maxHeartbeats 800000

open CategoryTheory MonoidalCategory Limits

universe v u


noncomputable section

namespace VecInstances

section AutomaticInstances

variable (k : Type u) [Field k]


example : Category (Vec k) := inferInstance

example : Preadditive (Vec k) := inferInstance

example : Linear k (Vec k) := inferInstance

example : Abelian (Vec k) := inferInstance


example : MonoidalCategory (Vec k) := inferInstance

example : MonoidalPreadditive (Vec k) := inferInstance

example : MonoidalLinear k (Vec k) := inferInstance

example : BraidedCategory (Vec k) := inferInstance

example : SymmetricCategory (Vec k) := inferInstance

example : MonoidalClosed (Vec k) := inferInstance


-- Mathlib registers only `RightRigidCategory (FGModuleCat K)`.
-- `LeftRigidCategory` / `RigidCategory` are existing BraidedCategory constructions,
-- not registered as instances (Mathlib: "not canonical enough"). Use those defs.
example : RigidCategory (Vec k) := BraidedCategory.rigidCategoryOfRightRigidCategory

example : RightRigidCategory (Vec k) := inferInstance

example : LeftRigidCategory (Vec k) := BraidedCategory.leftRigidCategoryOfRightRigidCategory


example : HasFiniteLimits (Vec k) := inferInstance

example : HasFiniteColimits (Vec k) := inferInstance

example : HasFiniteCoproducts (Vec k) := inferInstance

example : HasBinaryBiproducts (Vec k) := inferInstance


example : HasForget₂ (Vec k) (ModuleCat k) := inferInstance


example (X Y : Vec k) : Module.Finite k (X ⟶ Y) := inferInstance


example : 𝟙_ (Vec k) = FGModuleCat.of k k := rfl


example : Algebra k (End (𝟙_ (Vec k))) := inferInstance

end AutomaticInstances
end VecInstances
end
