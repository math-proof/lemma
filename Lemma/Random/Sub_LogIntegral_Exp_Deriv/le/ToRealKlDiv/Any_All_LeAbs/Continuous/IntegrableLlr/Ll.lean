module
public import Lemma.Random.Sub_LogIntegral_Exp_Deriv.le.ToRealKlDiv.Any_All_LeAbs.Measurable.IntegrableLlr.Ll
open InformationTheory MeasureTheory Random Real


/--
A bounded continuous test function obeys the same Donsker–Varadhan upper bound as a bounded
measurable one. On a Borel space continuity supplies measurability, so the expression stays at most
the Kullback–Leibler divergence.
-/
@[path]
private lemma main
  [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
  {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {f : α → ℝ}
-- given
  (h₀ : ν ≪ μ)
  (hint : Integrable (llr ν μ) ν)
  (hf : Continuous f)
  (hC : ∃ C, ∀ x, |f x| ≤ C) :
-- imply
  ∫ x, f x ∂ν - log (∫ x, exp (f x) ∂μ) ≤ (klDiv ν μ).toReal :=
-- proof
  Sub_LogIntegral_Exp_Deriv.le.ToRealKlDiv.Any_All_LeAbs.Measurable.IntegrableLlr.Ll h₀ hint hf.measurable hC


-- created on 2026-11-02
-- updated on 2026-12-11
