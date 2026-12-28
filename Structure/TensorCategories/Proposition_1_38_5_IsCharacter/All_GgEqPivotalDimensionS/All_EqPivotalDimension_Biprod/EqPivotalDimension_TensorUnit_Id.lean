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
@[expose] public section
open CategoryTheory MonoidalCategory Category Limits


namespace TensorCategories

universe w v u
variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
section
variable [PivotalCategory C]
/-- EGNO Proposition 1.38.5: the pivotal dimension is a character of the Grothendieck
ring (multiplicative on tensor products, additive on biproducts, and sending the unit to
1). -/
structure Proposition_1_38_5_IsCharacter [Preadditive C] [HasBinaryBiproducts C] : Prop where
  multiplicativity : ∀ (V W : C), pivotalDimension C (V ⊗ W) =
    pivotalDimension C V ≫ pivotalDimension C W
  additivity : ∀ (X Y : C), pivotalDimension C (Limits.biprod X Y) =
    pivotalDimension C X + pivotalDimension C Y
  unitality : pivotalDimension C (𝟙_ C) = 𝟙 (𝟙_ C)
end

end TensorCategories
