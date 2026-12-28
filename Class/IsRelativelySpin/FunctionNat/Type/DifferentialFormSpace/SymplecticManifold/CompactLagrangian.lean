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
public import Class.IsTransverseIntersection.FunctionNat.Type.DifferentialFormSpace.SymplecticManifold.CompactLagrangian.HamiltonianDiffeomorphism
@[expose] public section
open DifferentialFormSpace


/-- Relative spin condition on $L \subset M$: existence of a closed 2-form $\beta$ on $M$ whose
pullback to $L$ is exact, used to orient moduli spaces in Lagrangian Floer theory. -/
class IsRelativelySpin
    {Ω_M : ℕ → Type*} {VF_M : Type*}
    [inst_M : DifferentialFormSpace Ω_M VF_M]
    (S : SymplecticManifold Ω_M VF_M)
    (L : CompactLagrangian S) : Prop where
  spin_lift : ∃ (β : Ω_M 2),
    inst_M.d β = 0 ∧
    ∃ (γ : L.Ω_L 1), L.inclusion.pullback β = L.inst_L.d γ
