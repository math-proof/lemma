module
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
@[expose] public section
open MeasureTheory ENNReal Set


namespace LebesgueIntegration

/-- The signed Lebesgue integral of a real-valued function over `E` with respect to
`μ` (Melrose Def 4.4). -/
noncomputable abbrev signedIntegral {X : Type*} [MeasurableSpace X] (f : X → ℝ) (E : Set X) (μ : Measure X := by volume_tac) : ℝ :=
  ∫ x in E, f x ∂μ

end LebesgueIntegration
