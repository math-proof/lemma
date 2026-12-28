module
public import Def.v1.Atlas.GeometryOfManifolds.code.HamiltonianVectorFields.Part3
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.HamiltonianVectorFields
public import Def.v1.Atlas.GeometryOfManifolds.code.ArnoldConjecture.Part3
public import Structure.ActionFunctional.Type.FunctionLoopSpaceReal.Type.FunctionCriticalPointLoopSpace.FunctionCriticalPointFunction_Real.All_EqCritEvalS.InjectiveCritEval
public import Structure.ActionFunctionalWithBijection.ActionFunctional.FunctionCriticalPointFixedPointHnd.All_EqEvalHndCritToFix.FunctionFixedPointHndCriticalPoint.All_EqCritEvalFixToCrit
public import Structure.FloerComplex.FunctionIntType.All_AddCommGroupCF.All_FunctionCFS.All_EqDifferentialAdd_1Differential.Nat.EqTotalRankCard
public import Class.HasFloerHomologyRank.FunctionNat.Type.DifferentialFormSpace.SymplecticManifold.HamiltonianDiffeomorphism.IsNondegenerate
public import Structure.FloerComplexGradedRank.FunctionNatS.EqSum_RankCFTotalRank.All_ImpLtManifoldDimHbetti_EqRankCF_0
public import Structure.CompactLagrangian.FunctionNat.Type.DifferentialFormSpace_VF_L.DFSMorphism_VF_L_VF_M.EqPullbackInclusionΩ_0
public import Class.HasLagrangianIntersectionData.FunctionNat.Type.DifferentialFormSpace.SymplecticManifold.CompactLagrangian.HamiltonianDiffeomorphism
@[expose] public section
open DifferentialFormSpace


/-- Vanishing of Betti numbers of $L$ above its dimension: $b_i(L) = 0$ for $i > \dim L$. -/
class IsTransverseIntersection
    {Ω_M : ℕ → Type*} {VF_M : Type*}
    [inst_M : DifferentialFormSpace Ω_M VF_M]
    (S : SymplecticManifold Ω_M VF_M)
    (L : CompactLagrangian S)
    (ψ : HamiltonianDiffeomorphism S) : Prop where
  jointly_spanning : ∀ (α : Ω_M 1),
    L.inclusion.pullback α = (0 : L.Ω_L 1) →
    L.inclusion.pullback (ψ.φ.pullback α) = (0 : L.Ω_L 1) →
    α = 0
