import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.NormedSpace.RieszThorin.Part3
import Notation.Analysis.Real.Numbers
open MeasureTheory
open scoped ENNReal


/--
[RieszThorin](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/FunctionalAnalysis/RieszThorin.lean)
-/
@[path]
private lemma main
  [Finite ι] [Finite κ]
  [MeasurableSpace ι] [MeasurableSpace κ]
  [MeasurableSingletonClass ι] [MeasurableSingletonClass κ]
  {p₀ p₁ q₀ q₁ p q M₀ M₁ : ℝ₊}
  {θ : ℝ}
  {T : (ι → Complex) →ₗ[Complex] (κ → Complex)}
-- given
  (h_θ₀ : θ ≥ 0)
  (h_θ₁ : θ ≤ 1)
  (h_p₀ : p₀ ≥ 1)
  (h_p₁ : p₁ ≥ 1)
  (h_p : p ≥ 1)
  (h_q₀ : q₀ ≥ 1)
  (h_q₁ : q₁ ≥ 1)
  (h_q : q ≥ 1)
  (h_p_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
  (h_q_eq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
  (h₀ : ∀ f : ι → Complex, eLpNorm (T f) q₀ (Measure.count : Measure κ) ≤ M₀ * eLpNorm f p₀ (Measure.count : Measure ι))
  (h₁ : ∀ f : ι → Complex, eLpNorm (T f) q₁ (Measure.count : Measure κ) ≤ M₁ * eLpNorm f p₁ (Measure.count : Measure ι))
  (f : ι → Complex) :
-- imply
  eLpNorm (T f) q (Measure.count : Measure κ) ≤ M₀ ^ (1 - θ) * M₁ ^ θ * eLpNorm f p (Measure.count : Measure ι) := by
-- proof
  apply FunctionalAnalysis.RieszThorinWanted.riesz_thorin_finite h_θ₀ h_θ₁ h_p₀ h_p₁ h_p h_q₀ h_q₁ h_q h_p_eq h_q_eq T h₀ h₁

/--
[RieszThorin](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/FunctionalAnalysis/RieszThorin.lean)
-/
@[path]
private lemma riesz_thorin_le
  [Fintype ι] [Fintype κ]
  [MeasurableSpace ι] [MeasurableSpace κ]
  [MeasurableSingletonClass ι] [MeasurableSingletonClass κ]
  {p₀ p₁ q₀ q₁ p q M₀ M₁ : ℝ₊}
  {θ : ℝ}
  {T : (ι → Complex) →ₗ[Complex] (κ → Complex)}
-- given
  (h_θ₀ : θ ≥ 0)
  (h_θ₁ : θ ≤ 1)
  (h_p₀ : p₀ ≥ 1)
  (h_p₁ : p₁ ≥ 1)
  (h_p : p ≥ 1)
  (h_q₀ : q₀ ≥ 1)
  (h_q₁ : q₁ ≥ 1)
  (h_q : q ≥ 1)
  (h_p_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
  (h_q_eq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
  (h₀ : ∀ f : ι → Complex, eLpNorm (T f) q₀ (Measure.count : Measure κ) ≤ M₀ * eLpNorm f p₀ (Measure.count : Measure ι))
  (h₁ : ∀ f : ι → Complex, eLpNorm (T f) q₁ (Measure.count : Measure κ) ≤ M₁ * eLpNorm f p₁ (Measure.count : Measure ι))
  (f : ι → Complex) :
-- imply
  eLpNorm (T f) q (Measure.count : Measure κ) ≤ M₀ ^ (1 - θ) * M₁ ^ θ * eLpNorm f p (Measure.count : Measure ι) := by
-- proof
  apply FunctionalAnalysis.RieszThorinWanted.riesz_thorin h_θ₀ h_θ₁ h_p₀ h_p₁ h_p h_q₀ h_q₁ h_q h_p_eq h_q_eq T h₀ h₁


-- created on 2026-10-10
-- updated on 2026-12-16
