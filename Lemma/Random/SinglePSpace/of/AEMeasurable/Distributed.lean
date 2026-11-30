module
public import Initialize.Tactic.Attr.Basic
public import Class.Probability.Rv
open MeasureTheory
public section


@[path]
private lemma main
  [MeasurableSpace Ω]
  [μ : ReferenceMeasure α]
  {π : Measure Ω} [IsProbabilityMeasure π]
  {x : Ω → α}
  {ρ : α → ENNReal}
-- given
  (hρ : Measurable ρ)
  (h : π.map x = μ.measure.withDensity ρ)
  (hx : AEMeasurable x π) :
-- imply
  SinglePSpace π x := by
-- proof
  exact {
    toIsProbabilityMeasure := inferInstance
    aemeasurable := hx
    exists_distribution := ⟨ρ, hρ, h⟩
  }


-- created on 2026-10-07
-- updated on 2026-11-29
