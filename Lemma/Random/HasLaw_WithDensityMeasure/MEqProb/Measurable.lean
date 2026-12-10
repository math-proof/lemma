import Lemma.Random.Distributed.is.EqAe_Prob
open MeasureTheory ProbabilityTheory Random


@[path]
private lemma main
  [MeasurableSpace Ω]
  [μ : ReferenceMeasure α]
  {π : Measure Ω}
  {x : Ω → α} [SinglePSpace π x]
  {ρ : α → ENNReal}
-- given
  (hρ : Measurable ρ)
  (h : π.prob x =ᵐ[μ.measure] ρ) :
-- imply
  HasLaw x (μ.measure.withDensity ρ) π :=
-- proof
  (Distributed.is.EqAe_Prob hρ).mpr h


-- created on 2023-04-30
-- updated on 2026-11-17
