/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/ExactModuleCategory.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Monoidal.Category
public import Structure.v1.Atlas.TensorCategories.code.ModuleCategory.Part2
public import Abbrev.CategoryTheory.TypeMax.Definition_2_2_1
public import Abbrev.v1.Atlas.TensorCategories.code.FiniteAbelianCategoryDef
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Simple
public import Mathlib.CategoryTheory.Preadditive.Schur
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Noetherian
public import Mathlib.RingTheory.Finiteness.Defs
public import Class.v1.Atlas.TensorCategories.code.ExactModuleCategory
public import Class.CategoryTheory.ExactModuleCategory.QuasiFrobeniusProperty.Type.Category
public import Instance.Injective.Type
public import Instance.Projective.Type
public import Class.CategoryTheory.ExactModuleCategory.ModuleRigidityCompat.Type.Category.MonoidalCategory.LeftRigidCategory.Type.Category.ExactModuleCategory

@[expose] public section

set_option maxHeartbeats 400000

universe v₁ v₂ v₃ u₁ u₂ u₃


namespace CategoryTheory

open Category MonoidalCategory LeftModCat Limits

namespace ExactModuleCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

variable {M : Type u₂} [Category.{v₂} M] [ExactModuleCategory C M]

/-- The hom-set adjunction `(A ⟶ P ⊗ N) ≃ ((*P) ⊗ A ⟶ N)` extracted from the
`ModuleRigidityCompat` data. -/
def modHomTensorAdj
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [LeftRigidCategory C]
    {M : Type u₂} [Category.{v₂} M] [ExactModuleCategory C M]
    [ModuleRigidityCompat C M]
    (P : C) (N A : M) : (A ⟶ P ⊗ᵐ N) ≃ ((ᘁP) ⊗ᵐ A ⟶ N) where
  toFun := ModuleRigidityCompat.modRigidForward P N A
  invFun := ModuleRigidityCompat.modRigidBackward P N A
  left_inv := ModuleRigidityCompat.modRigid_right_inv P N A
  right_inv := ModuleRigidityCompat.modRigid_left_inv P N A

end ExactModuleCategory
end CategoryTheory
