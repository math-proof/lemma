module
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
@[expose] public section

open MeasureTheory

namespace MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted

/-- The second marginal of a finite measure is finite. -/
instance isFiniteMeasure_map_snd
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure (X × Y)} [IsFiniteMeasure μ] :
    IsFiniteMeasure (μ.map Prod.snd) :=
  Measure.isFiniteMeasure_map μ Prod.snd

end MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted
