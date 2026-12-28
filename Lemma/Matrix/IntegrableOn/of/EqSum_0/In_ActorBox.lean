import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Class.Probability.Process.GeneratorMatrix
import Structure.Dynamics.ActorCritic.Part6
import Def.Probability.Process.FrozenInvariantLaw
import Structure.FrozenResolventWitness.FunctionEuclideanVec_FunctionFunctionS_Real.All_ImpEq_0LeSum_Abs_MulDivCMixHMixΓ_Sum_Abs.All_ImpEqS
import Structure.FrozenInvariantLawWitness.FunctionEuclideanVec_Function_Real.All_InvariantLaw.All_FunctionInvariantLaw.All_LeSum_Abs_MulDivMulCMixHMixLQHQ_Γ_Dist
import Class.MatrixExponentialMixingBound.Real.FunctionEuclideanVec_Matrix.Real.Real
import Lemma.Real.Norm.le.Sum_Abs
open Filter MeasureTheory


@[path]
private lemma main
  {S : Type*} [Fintype S] [DecidableEq S]
  {d : ℕ}
  {r : ℝ}
  {Q : EuclideanVec d → Matrix S S ℝ}
  {θ : EuclideanVec d}
  {ξ : S → ℝ}
-- given
  (h₀ : θ ∈ actor_box d r)
  (h₁ : ∑ i, ξ i = 0)
  (hMix : UniformExponentialMixing r Q) :
-- imply
  IntegrableOn (fun t => hMix.semigroup.toFun θ t ξ) (Set.Ioi 0) := by
-- proof
  have hbound : IntegrableOn (fun t => hMix.cMix * (∑ i, |ξ i|) * Real.exp (-hMix.γ * t)) (Set.Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hMix.γ_pos).const_mul _
  refine hbound.mono' (hMix.solves_equation θ h₀ ξ).cont.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_))
  calc
    _ ≤ _ := Real.Norm.le.Sum_Abs _
    _ ≤ _ := hMix.mixing θ h₀ ξ h₁ t (le_of_lt ht)
    _ = _ := by ring


-- created on 2026-09-26
