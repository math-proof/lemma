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
@[expose] public section
open DifferentialFormSpace


attribute [instance] CompactLagrangian.inst_L

/-- Data for the Lagrangian Arnold conjecture: cohomology of $L$, dimension, total Betti number
$\sum_i b_i(L) \ge 2$, and the intersection number $\# (L \cap \psi(L))$. -/
class HasLagrangianIntersectionData
    {Ω_M : ℕ → Type*} {VF_M : Type*}
    [inst_M : DifferentialFormSpace Ω_M VF_M]
    (S : SymplecticManifold Ω_M VF_M)
    (L : CompactLagrangian S)
    (ψ : HamiltonianDiffeomorphism S) where
  numIntersections : ℕ
  H_L : ℕ → Type*
  H_L_addCommGroup : ∀ k, AddCommGroup (H_L k)
  H_L_module : ∀ k, Module ℝ (H_L k)
  H_L_finiteDimensional : ∀ k, FiniteDimensional ℝ (H_L k)
  lagrangianDim : ℕ
  totalBettiL : ℕ
  totalBettiL_eq : totalBettiL = (Finset.range (lagrangianDim + 1)).sum
    (fun i => @Module.finrank ℝ (H_L i) _ (H_L_addCommGroup i).toAddCommMonoid (H_L_module i))
  betti_ge_two : totalBettiL ≥ 2
