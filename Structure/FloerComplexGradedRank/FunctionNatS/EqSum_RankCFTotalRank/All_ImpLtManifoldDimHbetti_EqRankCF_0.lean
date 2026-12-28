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
@[expose] public section
open DifferentialFormSpace


/-- Floer's isomorphism (graded): $HF^i(M, \varphi) \cong H^i(M, \mathbb{R})$ for a Hamiltonian
diffeomorphism on a compact symplectic manifold, hence Arnold's lower bound
$\#\mathrm{Fix}(\varphi) \ge \sum_i b_i(M)$. -/
structure FloerComplexGradedRank
    {Ω : ℕ → Type*} {VF : Type*}
    [inst : DifferentialFormSpace Ω VF]
    {S : SymplecticManifold Ω VF}
    {f : HamiltonianDiffeomorphism S}
    [hnd : IsNondegenerate S f]
    [hbetti : @HasBettiNumbers Ω VF inst]
    (FC : FloerComplex S f) where
  rankCF : ℕ → ℕ
  rankCF_sum : (Finset.range (hbetti.manifoldDim + 1)).sum rankCF = FC.totalRank
  rankCF_vanish : ∀ i, hbetti.manifoldDim < i → rankCF i = 0
