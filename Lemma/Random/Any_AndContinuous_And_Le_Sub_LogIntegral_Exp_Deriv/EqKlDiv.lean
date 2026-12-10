module
public import Lemma.Random.Any_AndContinuous_And_Le_Sub_LogIntegral_Exp_Deriv.NotLl
public import Lemma.Random.Any_AndContinuous_And_Le_Sub_LogIntegral_Exp_Deriv.NotIntegrableLlr.Ll
open InformationTheory MeasureTheory Random Real


/--
If the Kullback–Leibler divergence is infinite, a bounded continuous test function makes the
Donsker–Varadhan expression larger than any prescribed real. The obstruction is either a singular
part or a non-integrable log-likelihood ratio, and both are visible to continuous functions.
-/
@[path]
private lemma main
  [TopologicalSpace α] [PolishSpace α] [MeasurableSpace α] [BorelSpace α]
  {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
-- given
  (h : klDiv ν μ = ⊤)
  (M : ℝ) :
-- imply
  ∃ f : α → ℝ, Continuous f ∧ (∃ C, ∀ x, |f x| ≤ C) ∧ M ≤ ∫ x, f x ∂ν - log (∫ x, exp (f x) ∂μ) := by
-- proof
  if hνμ : ν ≪ μ then
    exact Any_AndContinuous_And_Le_Sub_LogIntegral_Exp_Deriv.NotIntegrableLlr.Ll hνμ
      ((klDiv_eq_top_iff).mp h hνμ) M
  else
    exact Any_AndContinuous_And_Le_Sub_LogIntegral_Exp_Deriv.NotLl hνμ M

/--
If the Kullback–Leibler divergence is infinite, a bounded continuous test function makes the
Donsker–Varadhan expression larger than any prescribed real. The obstruction is either a singular
part or a non-integrable log-likelihood ratio, and both are visible to continuous functions.
-/
@[path]
private lemma eqtop
  [TopologicalSpace α] [PolishSpace α] [MeasurableSpace α] [BorelSpace α]
  {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
-- given
  (h : klDiv ν μ = ⊤)
  (M : ℝ) :
-- imply
  ∃ f : α → ℝ, Continuous f ∧ (∃ C, ∀ x, |f x| ≤ C) ∧ M ≤ ∫ x, f x ∂ν - log (∫ x, exp (f x) ∂μ) := by
-- proof
  if hνμ : ν ≪ μ then
    exact Any_AndContinuous_And_Le_Sub_LogIntegral_Exp_Deriv.NotIntegrableLlr.Ll hνμ
      ((klDiv_eq_top_iff).mp h hνμ) M
  else
    exact Any_AndContinuous_And_Le_Sub_LogIntegral_Exp_Deriv.NotLl hνμ M


-- created on 2026-11-02
-- updated on 2026-12-10
