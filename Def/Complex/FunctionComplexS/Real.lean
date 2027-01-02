module
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
@[expose] public section


/-- The real-linear ellipse map `ζ ↦ ρ⁻¹ * (starRingEnd ℂ ζ) + c * ρ * ζ`. -/
noncomputable def Complex.KoebeQuarterWanted.koebeEll (ρ : ℝ) (c : ℂ) : ℂ →ₗ[ℝ] ℂ :=
  (LinearMap.mulLeft ℝ ((ρ⁻¹ : ℝ) : ℂ)).comp
    Complex.conjAe.toLinearEquiv.toLinearMap +
    LinearMap.mulLeft ℝ (c * (ρ : ℂ))
