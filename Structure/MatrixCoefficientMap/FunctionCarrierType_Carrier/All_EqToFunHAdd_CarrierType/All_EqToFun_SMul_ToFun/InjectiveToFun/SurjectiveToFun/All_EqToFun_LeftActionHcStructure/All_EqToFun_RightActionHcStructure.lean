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
public import Structure.SmoothSectionsFinite.Type.AddCommGroupCarrier.Module_Carrier.PS_IsHarishChandraBimodule.All_FGSpan.All_EqRightActionHc_structure.All_EqLeftActionHc_structure
@[expose] public section


universe u_mod
variable (R : Type*) [CommRing R]
variable (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra R 𝔤]
variable {R 𝔤}
structure MatrixCoefficientMap
    {Δ : TriangularDecomposition R 𝔤}
    (P : PrincipalSeriesBimodule Δ)
    (C : SmoothSectionsFinite Δ P.wt_lambda P.wt_mu)
    (inst_acg : AddCommGroup P.carrierType)
    (inst_mod : @Module R P.carrierType _ inst_acg.toAddCommMonoid)
    (hcP : @PS_IsHarishChandraBimodule R _ 𝔤 _ _ P.carrierType inst_acg inst_mod) where
  toFun : P.carrierType → C.carrier
  map_add : ∀ (a b : P.carrierType),
    toFun (@HAdd.hAdd P.carrierType P.carrierType P.carrierType
      (@instHAdd P.carrierType inst_acg.toAddGroup.toAdd) a b) =
      toFun a + toFun b
  map_smul : ∀ (r : R) (a : P.carrierType),
    toFun (@SMul.smul R P.carrierType
      inst_mod.toDistribMulAction.toMulAction.toSMul r a) =
      r • toFun a
  injective : Function.Injective toFun
  surjective : Function.Surjective toFun
  left_compat : ∀ (x : 𝔤) (f : P.carrierType),
    toFun (hcP.left_action x f) = C.hc_structure.left_action x (toFun f)
  right_compat : ∀ (x : 𝔤) (f : P.carrierType),
    toFun (hcP.right_action x f) = C.hc_structure.right_action x (toFun f)
