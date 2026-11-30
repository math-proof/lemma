module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Random.SinglePSpace.of.Measurable
public import Lemma.Measure.Count.eq.ProdCountS
public import Instance.Probability.Rv
public import Instance.Probability.JointRv
open MeasureTheory Random
public section


@[path]
private lemma main
  [MeasurableSpace Ω]
  [CountableMeasure α] [CountableMeasure β]
  [Countable α] [MeasurableSingletonClass α] [Countable β] [MeasurableSingletonClass β]
  {π : Measure Ω} [IsProbabilityMeasure π]
  {x : Ω → α} {y : Ω → β}
-- given
  (hx : _root_.Measurable x)
  (hy : _root_.Measurable y) :
-- imply
  SinglePSpace π (x, y) := by
-- proof
  have : CountableMeasure (α × β) := {
    toReferenceMeasure := ReferenceMeasure.prod
    measure_eq_count := by
      change (ReferenceMeasure.measure (α := α)).prod ReferenceMeasure.measure = Measure.count
      rw [CountableMeasure.measure_eq_count, CountableMeasure.measure_eq_count,
        ← Measure.Count.eq.ProdCountS]
  }
  have hμ : ReferenceMeasure.measure (α := α × β) = Measure.count := by
    change (ReferenceMeasure.measure (α := α)).prod ReferenceMeasure.measure = Measure.count
    rw [CountableMeasure.measure_eq_count, CountableMeasure.measure_eq_count,
      ← Measure.Count.eq.ProdCountS]
  have hacc : π.map (x, y) ≪ ReferenceMeasure.measure := by
    rw [hμ]
    intro s hs0
    rw [Measure.count_eq_zero_iff.mp hs0]
    apply measure_empty
  let q := (π.map (x, y)).rnDeriv ReferenceMeasure.measure
  exact {
    toIsProbabilityMeasure := inferInstance
    aemeasurable := (hx.prodMk hy).aemeasurable
    exists_distribution :=
      ⟨q, Measure.measurable_rnDeriv _ _, (Measure.withDensity_rnDeriv_eq _ _ hacc).symm⟩
  }


-- created on 2026-10-22
-- updated on 2026-11-29
