module
public import Initialize.Tactic.Attr.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Class.Probability.Rv
open MeasureTheory
public section


@[path]
private lemma main
  [MeasurableSpace Ω]
  [CountableMeasure α]
  [Countable α] [MeasurableSingletonClass α]
  {π : Measure Ω} [IsProbabilityMeasure π]
  {x : Ω → α}
-- given
  (hx : AEMeasurable x π) :
-- imply
  SinglePSpace π x := by
-- proof
  have hacc : π.map x ≪ ReferenceMeasure.measure := by
    rw [CountableMeasure.measure_eq_count]
    intro s hs0
    rw [Measure.count_eq_zero_iff.mp hs0]
    apply measure_empty
  let q : α → ENNReal := (π.map x).rnDeriv ReferenceMeasure.measure
  exact {
    toIsProbabilityMeasure := inferInstance
    aemeasurable := hx
    exists_distribution := ⟨q, Measure.measurable_rnDeriv _ _, (Measure.withDensity_rnDeriv_eq _ _ hacc).symm⟩
  }


-- created on 2026-10-23
-- updated on 2026-11-29
