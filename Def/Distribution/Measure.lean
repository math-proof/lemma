module
public import Mathlib.Probability.HasLaw
public import Structure.Probability.Rv
@[expose] public section
open MeasureTheory ProbabilityTheory


def Distribution.measure
    {Ω α : Type*}
    [MeasurableSpace Ω]
    [ReferenceMeasure α]
    {π : Measure Ω} {ρ : α → ENNReal}
    (_ : Distribution π ρ) :
    Measure Ω :=
  π
