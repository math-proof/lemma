module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
@[expose] public section


namespace FrameSingularity

open Real Complex in
noncomputable def circleIntegral1Form (α : ℝ × ℝ → ℝ × ℝ) (ρ : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..(2 * π),
    let p := (ρ * Real.cos t, ρ * Real.sin t)
    let tangent := (-ρ * Real.sin t, ρ * Real.cos t)
    (α p).1 * tangent.1 + (α p).2 * tangent.2

end FrameSingularity
