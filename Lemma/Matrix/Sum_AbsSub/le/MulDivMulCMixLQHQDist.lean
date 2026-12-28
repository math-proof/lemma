import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Class.Probability.Process.GeneratorMatrix
import Structure.Dynamics.ActorCritic.Part6
import Def.Probability.Process.FrozenInvariantLaw
import Structure.FrozenResolventWitness.FunctionEuclideanVec_FunctionFunctionS_Real.All_ImpEq_0LeSum_Abs_MulDivCMixHMixΓ_Sum_Abs.All_ImpEqS
import Structure.FrozenInvariantLawWitness.FunctionEuclideanVec_Function_Real.All_InvariantLaw.All_FunctionInvariantLaw.All_LeSum_Abs_MulDivMulCMixHMixLQHQ_Γ_Dist
import Class.MatrixExponentialMixingBound.Real.FunctionEuclideanVec_Matrix.Real.Real
import Lemma.Real.ActorBoxProjection.in.ActorBox.of.Ge_0
import Lemma.Real.Dist.le.Dist.of.EuclideanVec


@[path]
private lemma main
  {S : Type*} [Fintype S] [DecidableEq S]
  {d : ℕ}
  {r : ℝ}
  {Q : EuclideanVec d → Matrix S S ℝ}
  {hMix : UniformExponentialMixing r Q}
-- given
  (w : FrozenInvariantLawWitness r Q hMix)
  (θ θ' : EuclideanVec d) :
-- imply
  ∑ i, |w.μ (actor_box_projection r θ) i - w.μ (actor_box_projection r θ') i| ≤ hMix.cMix * hMix.hQ.lQ / hMix.γ * dist θ θ' := by
-- proof
  have hr := hMix.hQ.r_pos.le
  apply (w.lipschitz _ (Real.ActorBoxProjection.in.ActorBox.of.Ge_0 hr θ) _ (Real.ActorBoxProjection.in.ActorBox.of.Ge_0 hr θ')).trans (mul_le_mul_of_nonneg_left (Real.Dist.le.Dist.of.EuclideanVec r θ θ') _)
  exact div_nonneg (mul_nonneg (by linarith [hMix.cMix_ge_one]) hMix.hQ.lQ_nonneg) hMix.γ_pos.le


-- created on 2026-09-26
