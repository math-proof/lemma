/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/ArnoldConjecture.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Def.v1.Atlas.GeometryOfManifolds.code.HamiltonianVectorFields.Part3
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.HamiltonianVectorFields
public import Def.v1.Atlas.GeometryOfManifolds.code.ArnoldConjecture.Part3
public import Structure.ActionFunctional.Type.FunctionLoopSpaceReal.Type.FunctionCriticalPointLoopSpace.FunctionCriticalPointFunction_Real.All_EqCritEvalS.InjectiveCritEval
public import Structure.ActionFunctionalWithBijection.ActionFunctional.FunctionCriticalPointFixedPointHnd.All_EqEvalHndCritToFix.FunctionFixedPointHndCriticalPoint.All_EqCritEvalFixToCrit
public import Structure.FloerComplex.FunctionIntType.All_AddCommGroupCF.All_FunctionCFS.All_EqDifferentialAdd_1Differential.Nat.EqTotalRankCard
public import Class.HasFloerHomologyRank.FunctionNat.Type.DifferentialFormSpace.SymplecticManifold.HamiltonianDiffeomorphism.IsNondegenerate
public import Structure.FloerComplexGradedRank.FunctionNatS.EqSum_RankCFTotalRank.All_ImpLtManifoldDimHbetti_EqRankCF_0
@[expose] public section
open DifferentialFormSpace


/-- A compact Lagrangian submanifold $L \hookrightarrow (M, \omega)$: the pullback of $\omega$ to
$L$ vanishes, $\iota^* \omega = 0$. -/
structure CompactLagrangian
    {Ω_M : ℕ → Type*} {VF_M : Type*}
    [inst_M : DifferentialFormSpace Ω_M VF_M]
    (S : SymplecticManifold Ω_M VF_M) where
  Ω_L : ℕ → Type*
  VF_L : Type*
  [inst_L : DifferentialFormSpace Ω_L VF_L]
  inclusion : DFSMorphism Ω_L VF_L Ω_M VF_M
  lagrangian : inclusion.pullback S.ω = 0
