module
public import Class.Probability.Rv
@[expose] public section
open MeasureTheory


/-- Matches the `ReferenceMeasure (Fin n → α)` instance above (counting measure).
Also provides that `ReferenceMeasure` via `extends`. Construct other instances by
filling the parent fields (or `toReferenceMeasure := …`) plus `measure_eq_count`. -/
noncomputable instance {n : ℕ} {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] :
    CountableMeasure (Fin n → α) where
  measure := (Measure.count : Measure (Fin n → α))
  toSigmaFinite := inferInstance
  measure_eq_count := rfl
