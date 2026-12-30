module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Notation.Algebra.Power
public import Def.v1.Atlas.BooleanFunctions.code.BorelCoordSymmetrization
open MeasureTheory ProbabilityTheory Real Set GaussianStability
public section


namespace GaussianStability

/--
[EuclideanSpace.updateCoord_same](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/BorelCoordSymmetrization.lean)
-/
theorem EuclideanSpace.updateCoord_same
  {n : ℕ}
  {x : EuclideanSpace ℝ (Fin n)}
  {i : Fin n}
  {t : ℝ} :
-- imply
  (x.updateCoord i t) i = t := by
-- proof
  simp [EuclideanSpace.updateCoord, Function.update_self]

end GaussianStability

namespace GaussianStability

/--
[EuclideanSpace.updateCoord_ne](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/BorelCoordSymmetrization.lean)
-/
theorem EuclideanSpace.updateCoord_ne
  {n : ℕ}
  {x : EuclideanSpace ℝ (Fin n)}
  {i j : Fin n}
  {t : ℝ}
-- given
  (h : j ≠ i) :
-- imply
  (x.updateCoord i t) j = x j := by
-- proof
  simp [EuclideanSpace.updateCoord, Function.update_of_ne h]

end GaussianStability

namespace GaussianStability

/--
[one_dim_noise_stability_le_threshold](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/Borel.lean)
-/
private lemma main
  (g : ℝ → ℝ)
  (ρ c : ℝ)
  (h : ∀ t, g t ∈ Icc (-1 : ℝ) 1)
  (h' : ∫ t, g t ∂(gaussianReal 0 1) = c)
  (h'' : ρ ≥ 0)
  (h''' : ρ ≤ 1) :
  ∫ t, g t * (∫ z, g (ρ * t + √(1 - ρ²) * z) ∂(gaussianReal 0 1)) ∂(gaussianReal 0 1) ≤
    ∫ t, thresholdFn c t * (∫ z, thresholdFn c (ρ * t + √(1 - ρ²) * z) ∂(gaussianReal 0 1)) ∂(gaussianReal 0 1) := by
  sorry

end GaussianStability

namespace GaussianStability

/--
[fiber_stability_le_symmetrized](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/BorelCoordSymmetrization.lean)
-/
theorem fiber_stability_le_symmetrized
  {n : ℕ}
  {i : Fin n}
  {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {ρ : ℝ}
  {x : EuclideanSpace ℝ (Fin n)}
-- given
  (h : ∀ t, f t ∈ Icc (-1 : ℝ) 1)
  (h' : ρ ≥ 0)
  (h'' : ρ ≤ 1) :
-- imply
  fiberNoiseStability1D i f ρ x ≤ fiberNoiseStability1D_symmetrized i f ρ x := by
-- proof
  unfold fiberNoiseStability1D fiberNoiseStability1D_symmetrized
  apply main (fun t => f (x.updateCoord i t)) ρ (conditionalMean i f x)
  · exact fun t => h _
  · rfl
  · exact h'
  · exact h''

end GaussianStability


-- created on 2026-10-23
-- updated on 2026-12-30
