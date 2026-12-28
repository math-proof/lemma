module
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Class.Probability.Process.GeneratorMatrix
public import Structure.Dynamics.ActorCritic.Part6
public import Def.Probability.Process.FrozenInvariantLaw
public import Structure.FrozenResolventWitness.FunctionEuclideanVec_FunctionFunctionS_Real.All_ImpEq_0LeSum_Abs_MulDivCMixHMixΓ_Sum_Abs.All_ImpEqS
public import Structure.FrozenInvariantLawWitness.FunctionEuclideanVec_Function_Real.All_InvariantLaw.All_FunctionInvariantLaw.All_LeSum_Abs_MulDivMulCMixHMixLQHQ_Γ_Dist
@[expose] public section
open Matrix NormedSpace MeasureTheory


universe u
variable {S : Type u} [Fintype S] [DecidableEq S] {d : ℕ}
class MatrixExponentialMixingBound (r : ℝ) (Q : EuclideanVec d → Matrix S S ℝ) (cMix γ : ℝ) : Prop where
  bound : ∀ θ ∈ actor_box d r, ∀ ξ : S → ℝ, ∑ i, ξ i = 0 → ∀ t, 0 ≤ t →
    ∑ i, |(ξ ᵥ* exp (t • Q θ)) i| ≤ cMix * Real.exp (-γ * t) * ∑ i, |ξ i|
