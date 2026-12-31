/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BernsteinGelfandEquivalence.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Def.v1.Atlas.LieGroups.code.HCBimoduleProjectives.Part2
public import Lemma.Fin.All_Eq.of.All_Eq.All_Eq_RightAction.All_Eq_RightAction.All_Any_Eq_Sum_RightAction
public import Theorem.Int.IsInQPlus0
public import Theorem.Int.WeightLE.of.BruhatLE
public import Theorem.Int.Level1.ne.Top
public import Theorem.Int.FGUeaIotaRange
public import Def.v1.Atlas.LieGroups.code.CategoryO.Part3
public import Def.v1.Atlas.LieGroups.code.CategoryOII.Part3
public import Def.v1.Atlas.LieGroups.code.JantzenFiltration.Part2
public import Def.v1.Atlas.LieGroups.code.DufloJoseph.Part8
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Analysis.Complex.Basic
public import Def.v1.Atlas.LieGroups.code.BernsteinGelfandEquivalence
public import Structure.LieModuleMor.FunctionCarrierS.All_EqToLinearMap_U2045xToLinearMap
public import Structure.LieModuleIso.LieModuleMor.LieModuleMor.All_EqToLinearMapBackwardToLinearMapForward.All_EqToLinearMapForwardToLinearMapBackward
public import Structure.TlambdaData.Function_FunctionHYLieModuleObj.FunctionBrace_FunctionBraceHY₁FunctionBraceHY₂FunctionHCThetaOneHom.FunctionBrace_FunctionBraceHY₁FunctionBraceHY₂FunctionBraceHY₃Function_Function_FunctionComp_gfImpEqSToLinearMap_CompToLinearMapS.FunctionBrace_FunctionBraceHYFunctionIdYImpEqSToLinearMap_Id.FunctionBrace_FunctionBraceHY₁FunctionBraceHY₂Function_FunctionSurjectiveSToLinearMap.FunctionBrace_FunctionBraceHY₁FunctionBraceHY₂FunctionBraceHY₃Function_Function_FunctionExactToLinearMapS_FunctionSurjectiveToLinearMap_ExactToLinearMapSApplyHom.FunctionBrace_FunctionBrace_Function_Function_IsCategoryO_RdCarrierApplyObj_HY
public import Structure.HlambdaData.Function_LieBimodule.Function_IsInHCThetaOneApplyObj_Theta
public import Structure.IsInBlock_LambdaPlusP.IsCategoryO_RdCarrier.Any_EqGeneralizedEigenspaceCenterCarrier


public noncomputable section

open TensorProduct

universe u_R u_g u_mod

attribute [instance] LieModuleObj.instAddCommGroup LieModuleObj.instModule
  LieModuleObj.instLieRingModule LieModuleObj.instLieModule

variable {R : Type u_R} [CommRing R]

variable {g : Type u_g} [LieRing g] [LieAlgebra R g]

end
