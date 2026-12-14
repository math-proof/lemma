module
public import Mathlib.Probability.HasLaw
@[expose] public section
open MeasureTheory ProbabilityTheory


/--
Density-free law: `Distributed X μ π` means `X` has law `μ` under `π`.
Definitionally `HasLaw X μ π` (a.e. measurability + `π.map X = μ`).
-/
abbrev Distributed
  {Ω α : Type*}
  [MeasurableSpace Ω]
  [MeasurableSpace α]
  (X : Ω → α) (μ : Measure α) (π : Measure Ω) : Prop :=
  HasLaw X μ π
