module
public import Mathlib.Probability.HasLaw
public import Structure.Probability.Rv
@[expose] public section
open MeasureTheory ProbabilityTheory


def Distribution.density
    {Ω α : Type*}
    [MeasurableSpace Ω]
    [ReferenceMeasure α]
    {π : Measure Ω} {ρ : α → ENNReal}
    (_ : Distribution π ρ) :
    α → ENNReal :=
  ρ
