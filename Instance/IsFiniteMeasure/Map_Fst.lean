module
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
@[expose] public section

open MeasureTheory

namespace MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted

/-- The first marginal of a finite measure is finite. -/
instance isFiniteMeasure_map_fst
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure (X × Y)} [IsFiniteMeasure μ] :
    IsFiniteMeasure (μ.map Prod.fst) :=
  Measure.isFiniteMeasure_map μ Prod.fst

end MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted
