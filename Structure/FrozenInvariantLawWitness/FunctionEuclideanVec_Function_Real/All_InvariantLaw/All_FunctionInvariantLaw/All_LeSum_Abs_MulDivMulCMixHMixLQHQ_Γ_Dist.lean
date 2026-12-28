module
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Class.Probability.Process.GeneratorMatrix
public import Structure.Dynamics.ActorCritic.Part6
public import Def.Probability.Process.FrozenInvariantLaw
public import Structure.FrozenResolventWitness.FunctionEuclideanVec_FunctionFunctionS_Real.All_ImpEq_0LeSum_Abs_MulDivCMixHMixΓ_Sum_Abs.All_ImpEqS
@[expose] public section
open Matrix NormedSpace MeasureTheory


universe u
variable {S : Type u} [Fintype S] [DecidableEq S] {d : ℕ}
structure FrozenInvariantLawWitness (r : ℝ) (Q : EuclideanVec d → Matrix S S ℝ)
    (hMix : UniformExponentialMixing r Q) where
  μ : EuclideanVec d → S → ℝ
  invariant : ∀ θ ∈ actor_box d r, InvariantLaw (μ θ) (Q θ)
  unique : ∀ θ ∈ actor_box d r, ∀ ν, InvariantLaw ν (Q θ) → ν = μ θ
  lipschitz : ∀ θ ∈ actor_box d r, ∀ θ' ∈ actor_box d r,
    ∑ i, |μ θ i - μ θ' i| ≤ hMix.cMix * hMix.hQ.lQ / hMix.γ * dist θ θ'
