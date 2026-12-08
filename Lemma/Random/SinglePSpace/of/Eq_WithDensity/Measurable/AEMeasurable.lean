module
public import Initialize.Tactic.Attr.Basic
public import Instance.Probability.Rv
open MeasureTheory


/--
Build a joint `SinglePSpace π (x, y)` from an explicit density `p` of the joint law: if
`π.map (x, y)` equals the product reference measure with density `p`, then `(x, y)` admits
`p` as its distribution. The a.e. measurability of the pair is supplied directly.
-/
@[path]
private lemma main
  [MeasurableSpace Ω]
  [μ : ReferenceMeasure α]
  [ν : ReferenceMeasure β]
  {π : Measure Ω} [IsProbabilityMeasure π]
  {x : Ω → α}
  {y : Ω → β}
  {p : α × β → ENNReal}
-- given
  (hxy : AEMeasurable (fun ω => (x ω, y ω)) π)
  (hp : Measurable p)
  (hjoint : π.map (fun ω => (x ω, y ω)) = (μ.measure.prod ν.measure).withDensity p) :
-- imply
  SinglePSpace π (fun ω => (x ω, y ω)) := by
-- proof
  exact {
    toIsProbabilityMeasure := inferInstance
    aemeasurable := hxy
    exists_distribution := ⟨p, hp, hjoint⟩
  }

-- created on 2026-10-07
-- updated on 2026-12-08
