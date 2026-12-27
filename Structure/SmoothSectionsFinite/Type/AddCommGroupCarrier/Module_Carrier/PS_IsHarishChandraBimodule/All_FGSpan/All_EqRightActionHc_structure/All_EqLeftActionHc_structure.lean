/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/PrincipalSeries.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Def.v1.Atlas.LieGroups.code.VermaModules.Part7
public import Lemma.Int.WeightSubspace.eq.ToSubmoduleWeightSpace
public import Theorem.Int.IsInQPlus0
public import Def.v1.Atlas.LieGroups.code.CategoryO.Part3
public import Mathlib.Algebra.Lie.TensorProduct
public import Mathlib.Algebra.Lie.Submodule
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.RingTheory.Finiteness.Basic
public import Def.v1.Atlas.LieGroups.code.PrincipalSeries.Part5
public import Structure.LieGroupData.Type.Type.Function.Function_Function
@[expose] public section


universe u_mod
variable (R : Type*) [CommRing R]
variable (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra R 𝔤]
variable {R 𝔤}
structure SmoothSectionsFinite
    (Δ : TriangularDecomposition R 𝔤)
    (wt_lambda wt_mu : Δ.𝔥 →ₗ[R] R) where
  carrier : Type u_mod
  [carrier_acg : AddCommGroup carrier]
  [carrier_mod : Module R carrier]
  hc_structure : @PS_IsHarishChandraBimodule R _ 𝔤 _ _ carrier carrier_acg carrier_mod
  is_locally_finite : ∀ (f : carrier),
    (@Submodule.span R carrier _ carrier_acg.toAddCommMonoid carrier_mod
      (Set.range (fun x => hc_structure.left_action x f))).FG
  right_action_cartan_weight : ∀ (h : Δ.𝔥) (f : carrier),
    hc_structure.right_action (h : 𝔤) f =
      @SMul.smul R carrier
        carrier_mod.toDistribMulAction.toMulAction.toSMul
        (wt_mu h) f
  left_action_cartan_weight : ∀ (h : Δ.𝔥) (f : carrier),
    hc_structure.left_action (h : 𝔤) f =
      @SMul.smul R carrier
        carrier_mod.toDistribMulAction.toMulAction.toSMul
        (wt_lambda h) f

attribute [instance] SmoothSectionsFinite.carrier_acg SmoothSectionsFinite.carrier_mod
