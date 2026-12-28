module
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Class.Probability.Process.GeneratorMatrix
public import Structure.Dynamics.ActorCritic.Part6
public import Def.Probability.Process.FrozenInvariantLaw
@[expose] public section
open Matrix NormedSpace MeasureTheory


universe u
variable {S : Type u} [Fintype S] [DecidableEq S] {d : ℕ}
structure FrozenResolventWitness (r : ℝ) (Q : EuclideanVec d → Matrix S S ℝ)
    (hMix : UniformExponentialMixing r Q) where
  toFun : EuclideanVec d → (S → ℝ) → S → ℝ
  bound : ∀ θ ∈ actor_box d r, ∀ ξ : S → ℝ, ∑ i, ξ i = 0 →
    ∑ i, |toFun θ ξ i| ≤ hMix.cMix / hMix.γ * ∑ i, |ξ i|
  right_inverse : ∀ θ ∈ actor_box d r, ∀ ξ : S → ℝ, ∑ i, ξ i = 0 → toFun θ (ξ ᵥ* Q θ) = ξ
