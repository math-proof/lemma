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
public import Structure.MatrixCoefficientMap.FunctionCarrierType_Carrier.All_EqToFunHAdd_CarrierType.All_EqToFun_SMul_ToFun.InjectiveToFun.SurjectiveToFun.All_EqToFun_LeftActionHcStructure.All_EqToFun_RightActionHcStructure
public import Structure.LieGroupRepresentation.FunctionGC_Function.FunctionGC_Function.All_Eq.All_Eq
@[expose] public section


universe u_mod
variable (R : Type*) [CommRing R]
variable (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra R 𝔤]
variable {R 𝔤}
structure SmoothSectionsEval
    {Δ : TriangularDecomposition R 𝔤}
    {wt_lambda wt_mu : Δ.𝔥 →ₗ[R] R}
    (C : SmoothSectionsFinite Δ wt_lambda wt_mu)
    (G_data : LieGroupData Δ) where
  eval : C.carrier → G_data.G_c → R
  eval_linear : ∀ (r : R) (f₁ f₂ : C.carrier) (g : G_data.G_c),
    eval (r • f₁ + f₂) g = r * eval f₁ g + eval f₂ g
  eval_injective : ∀ (f₁ f₂ : C.carrier),
    (∀ g, eval f₁ g = eval f₂ g) → f₁ = f₂
