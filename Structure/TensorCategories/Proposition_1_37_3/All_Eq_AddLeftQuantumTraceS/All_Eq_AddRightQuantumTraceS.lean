/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/PivotalSpherical.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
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
@[expose] public section
open CategoryTheory MonoidalCategory Category Limits


namespace TensorCategories

universe w v u
variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
/-- EGNO Proposition 1.37.3: both left and right quantum traces are additive on short
exact sequences of objects compatible with the chosen morphisms to the double duals. -/
structure Proposition_1_37_3 : Prop where
  left_additive : ∀ [Preadditive C] {V W Q : C}
    (i : W ⟶ V) (p : V ⟶ Q)
    (aV : V ⟶ (Vᘁ)ᘁ) (aW : W ⟶ (Wᘁ)ᘁ) (aQ : Q ⟶ (Qᘁ)ᘁ)
    (_ : Mono i) (_ : Epi p)
    (_ : i ≫ p = 0)
    (_ : i ≫ aV = aW ≫ (iᘁ)ᘁ)
    (_ : p ≫ aQ = aV ≫ (pᘁ)ᘁ),
    leftQuantumTrace C aV = leftQuantumTrace C aW + leftQuantumTrace C aQ
  right_additive : ∀ [Preadditive C] {V W Q : C}
    (i : W ⟶ V) (p : V ⟶ Q)
    (aV : V ⟶ ᘁ(ᘁV)) (aW : W ⟶ ᘁ(ᘁW)) (aQ : Q ⟶ ᘁ(ᘁQ))
    (_ : Mono i) (_ : Epi p)
    (_ : i ≫ p = 0)
    (_ : i ≫ aV = aW ≫ leftAdjointMate (leftAdjointMate i))
    (_ : p ≫ aQ = aV ≫ leftAdjointMate (leftAdjointMate p)),
    rightQuantumTrace C aV = rightQuantumTrace C aW + rightQuantumTrace C aQ

end TensorCategories
