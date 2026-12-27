module
public import Mathlib.MeasureTheory.Integral.IntegrableOn
@[expose] public section
open MeasureTheory ENNReal Set


namespace LebesgueIntegration

/-- Integrability on `E` for a real-valued function, defined via Mathlib's
`IntegrableOn` (Melrose Def 4.1). -/
abbrev integrableOn {X : Type*} [MeasurableSpace X] (f : X → ℝ) (E : Set X) (μ : Measure X := by volume_tac) : Prop :=
  MeasureTheory.IntegrableOn f E μ

end LebesgueIntegration
