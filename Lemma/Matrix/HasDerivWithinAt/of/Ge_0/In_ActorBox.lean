import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Class.Probability.Process.GeneratorMatrix
import Structure.Dynamics.ActorCritic.Part6
import Def.Probability.Process.FrozenInvariantLaw
import Structure.FrozenResolventWitness.FunctionEuclideanVec_FunctionFunctionS_Real.All_ImpEq_0LeSum_Abs_MulDivCMixHMixΓ_Sum_Abs.All_ImpEqS
import Structure.FrozenInvariantLawWitness.FunctionEuclideanVec_Function_Real.All_InvariantLaw.All_FunctionInvariantLaw.All_LeSum_Abs_MulDivMulCMixHMixLQHQ_Γ_Dist
import Class.MatrixExponentialMixingBound.Real.FunctionEuclideanVec_Matrix.Real.Real
import Initialize.Tactic.Attr.Basic
open Matrix


@[path]
private lemma main
  {S : Type*} [Fintype S] [DecidableEq S]
  {d : ℕ}
  {r : ℝ}
  {Q : EuclideanVec d → Matrix S S ℝ}
  {θ : EuclideanVec d}
  {t : ℝ}
-- given
  (h₀ : θ ∈ actor_box d r)
  (h₁ : 0 ≤ t)
  (hMix : UniformExponentialMixing r Q)
  (ξ : S → ℝ) :
-- imply
  HasDerivWithinAt (fun s => hMix.semigroup.toFun θ s ξ) (hMix.semigroup.toFun θ t ξ ᵥ* Q θ) (Set.Ici t) t := by
-- proof
  simpa using (hMix.solves_equation θ h₀ ξ).hasDeriv t h₁


-- created on 2026-09-26
