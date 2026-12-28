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
public import Class.IsRelativelySpin.FunctionNat.Type.DifferentialFormSpace.SymplecticManifold.CompactLagrangian
@[expose] public section
open DifferentialFormSpace


/-- $H^1$-injectivity hypothesis: every closed 1-form on $L$ lifts to a closed 1-form on $M$ up
to an exact form, ensuring the inclusion $H^1(M) \to H^1(L)$ is surjective on representatives. -/
class HasH1Injectivity
    {Ω_M : ℕ → Type*} {VF_M : Type*}
    [inst_M : DifferentialFormSpace Ω_M VF_M]
    (S : SymplecticManifold Ω_M VF_M)
    (L : CompactLagrangian S) : Prop where
  h1_surjective : ∀ (α : L.Ω_L 1),
    L.inst_L.d α = 0 →
    ∃ (β : Ω_M 1), inst_M.d β = 0 ∧
      ∃ (γ : L.Ω_L 0), L.inclusion.pullback β = α + L.inst_L.d γ
