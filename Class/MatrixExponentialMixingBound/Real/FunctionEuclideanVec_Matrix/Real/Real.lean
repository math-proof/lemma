module
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Class.Probability.Process.GeneratorMatrix
public import Structure.Dynamics.ActorCritic.Part6
public import Structure.Probability.Process.FrozenInvariantLaw.Part2
@[expose] public section
open Matrix NormedSpace MeasureTheory


universe u
variable {S : Type u} [Fintype S] [DecidableEq S] {d : ℕ}
class MatrixExponentialMixingBound (r : ℝ) (Q : EuclideanVec d → Matrix S S ℝ) (cMix γ : ℝ) : Prop where
  bound : ∀ θ ∈ actor_box d r, ∀ ξ : S → ℝ, ∑ i, ξ i = 0 → ∀ t, 0 ≤ t →
    ∑ i, |(ξ ᵥ* exp (t • Q θ)) i| ≤ cMix * Real.exp (-γ * t) * ∑ i, |ξ i|
