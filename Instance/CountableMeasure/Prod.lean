module
public import Lemma.Measure.Count.eq.ProdCountS
public import Instance.Probability.Rv
@[expose] public section
open MeasureTheory


/-- Product of counting reference measures is again counting (`ReferenceMeasure.prod`). -/
noncomputable instance instCountableMeasureProd
    [CountableMeasure α] [CountableMeasure β]
    [Countable α] [MeasurableSingletonClass α] [Countable β] [MeasurableSingletonClass β] :
    CountableMeasure (α × β) where
  measure_eq_count := by
    change (ReferenceMeasure.measure : Measure α).prod ReferenceMeasure.measure = Measure.count
    rw [CountableMeasure.measure_eq_count, CountableMeasure.measure_eq_count,
      Measure.Count.eq.ProdCountS]
