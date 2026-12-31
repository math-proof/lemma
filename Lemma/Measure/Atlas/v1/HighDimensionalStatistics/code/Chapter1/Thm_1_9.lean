import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.v1.Atlas.HighDimensionalStatistics.code.Chapter1.Lemma_1_8
import Theorem.Measure.Atlas.v1.HighDimensionalStatistics.code.Chapter1.Lemma_1_8
import Lemma.Measure.Atlas.v1.HighDimensionalStatistics.code.Chapter1.Def_1_2
import Def.v1.Atlas.HighDimensionalStatistics.code.Chapter1.Def_1_2
open MeasureTheory Measure Real ProbabilityTheory BigOperators Finset Set


/--
[hoeffding_subgaussian_mgf](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter1/Thm_1_9.lean)
-/
@[path]
private lemma hoeffding_subgaussian_mgf
  [MeasurableSpace Ω]
  {μ : Measure Ω}
  [IsProbabilityMeasure μ]
  {X : Ω → ℝ}
  {a b : ℝ}
-- given
  (_hab : a < b)
  (hXm : Measurable X)
  (hXa : ∀ᵐ ω ∂μ, a ≤ X ω)
  (hXb : ∀ᵐ ω ∂μ, X ω ≤ b)
  (hmean : ∫ ω, X ω ∂μ = 0) :
-- imply
  HasSubgaussianMGF X ((‖b - a‖₊ / 2) ^ 2) μ := by
-- proof
  have hIcc : ∀ᵐ ω ∂μ, X ω ∈ Icc a b :=
    (hXa.and hXb).mono (fun ω ⟨ha, hb⟩ => ⟨ha, hb⟩)
  exact hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    hXm.aemeasurable hIcc hmean

/--
[hoeffding_sum_upper_tail](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter1/Thm_1_9.lean)
-/
@[path]
private lemma hoeffding_sum_upper_tail
  [MeasurableSpace Ω]
  {μ : Measure Ω}
  [IsProbabilityMeasure μ]
  {n : ℕ}
  {X : Fin n → Ω → ℝ}
  {a b : Fin n → ℝ}
  {t : ℝ}
-- given
  (hab : ∀ i, a i < b i)
  (hXm : ∀ i, Measurable (X i))
  (hXi : ∀ i, Integrable (X i) μ)
  (hXa : ∀ i, ∀ᵐ ω ∂μ, a i ≤ X i ω)
  (hXb : ∀ i, ∀ᵐ ω ∂μ, X i ω ≤ b i)
  (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
  (hX_indep : iIndepFun (β := fun _ : Fin n => ℝ) X μ)
  (ht : 0 < t) :
-- imply
  μ {ω | ∑ i, X i ω > t} ≤ ENNReal.ofReal (exp (-(2 * t ^ 2 / ∑ i, (b i - a i) ^ 2))) := by
-- proof
  sorry
private lemma hoeffding_sum_lower_tail
  [MeasurableSpace Ω]
  {μ : Measure Ω}
  [IsProbabilityMeasure μ]
  {n : ℕ}
  {X : Fin n → Ω → ℝ}
  {a b : Fin n → ℝ}
  {t : ℝ}
-- given
  (hab : ∀ i, a i < b i)
  (hXm : ∀ i, Measurable (X i))
  (hXi : ∀ i, Integrable (X i) μ)
  (hXa : ∀ i, ∀ᵐ ω ∂μ, a i ≤ X i ω)
  (hXb : ∀ i, ∀ᵐ ω ∂μ, X i ω ≤ b i)
  (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
  (hX_indep : iIndepFun (β := fun _ : Fin n => ℝ) X μ)
  (ht : 0 < t) :
-- imply
  μ {ω | ∑ i, X i ω < -t} ≤ ENNReal.ofReal (exp (-(2 * t ^ 2 / ∑ i, (b i - a i) ^ 2))) := by
-- proof
  sorry
private lemma hoeffding_sample_mean_upper_tail
  [MeasurableSpace Ω]
  {μ : Measure Ω}
  [IsProbabilityMeasure μ]
  {n : ℕ}
  {X : Fin n → Ω → ℝ}
  {a b : Fin n → ℝ}
  {t : ℝ}
-- given
  (hn : 0 < n)
  (hab : ∀ i, a i < b i)
  (hXm : ∀ i, Measurable (X i))
  (hXi : ∀ i, Integrable (X i) μ)
  (hXa : ∀ i, ∀ᵐ ω ∂μ, a i ≤ X i ω)
  (hXb : ∀ i, ∀ᵐ ω ∂μ, X i ω ≤ b i)
  (hX_indep : iIndepFun (β := fun _ : Fin n => ℝ) X μ)
  (ht : 0 < t) :
-- imply
  μ {ω | (∑ i, X i ω) / ↑n - (∑ i, ∫ ω', X i ω' ∂μ) / ↑n > t} ≤ ENNReal.ofReal (exp (-(2 * ↑n ^ 2 * t ^ 2 / ∑ i, (b i - a i) ^ 2))) := by
-- proof
  sorry
private lemma hoeffding_sample_mean_lower_tail
  [MeasurableSpace Ω]
  {μ : Measure Ω}
  [IsProbabilityMeasure μ]
  {n : ℕ}
  {X : Fin n → Ω → ℝ}
  {a b : Fin n → ℝ}
  {t : ℝ}
-- given
  (hn : 0 < n)
  (hab : ∀ i, a i < b i)
  (hXm : ∀ i, Measurable (X i))
  (hXi : ∀ i, Integrable (X i) μ)
  (hXa : ∀ i, ∀ᵐ ω ∂μ, a i ≤ X i ω)
  (hXb : ∀ i, ∀ᵐ ω ∂μ, X i ω ≤ b i)
  (hX_indep : iIndepFun (β := fun _ : Fin n => ℝ) X μ)
  (ht : 0 < t) :
-- imply
  μ {ω | (∑ i, X i ω) / ↑n - (∑ i, ∫ ω', X i ω' ∂μ) / ↑n < -t} ≤ ENNReal.ofReal (exp (-(2 * ↑n ^ 2 * t ^ 2 / ∑ i, (b i - a i) ^ 2))) := by
-- proof
  sorry
private lemma theorem_1_9_sample_mean
  [MeasurableSpace Ω]
  {μ : Measure Ω}
  [IsProbabilityMeasure μ]
  {n : ℕ}
  {X : Fin n → Ω → ℝ}
  {a b : Fin n → ℝ}
  {t : ℝ}
-- given
  (hn : 0 < n)
  (hab : ∀ i, a i < b i)
  (hXm : ∀ i, Measurable (X i))
  (hXi : ∀ i, Integrable (X i) μ)
  (hXa : ∀ i, ∀ᵐ ω ∂μ, a i ≤ X i ω)
  (hXb : ∀ i, ∀ᵐ ω ∂μ, X i ω ≤ b i)
  (hX_indep : iIndepFun (β := fun _ : Fin n => ℝ) X μ)
  (ht : 0 < t) :
-- imply
  μ {ω | (∑ i, X i ω) / ↑n - (∑ i, ∫ ω', X i ω' ∂μ) / ↑n > t} ≤ ENNReal.ofReal (exp (-(2 * ↑n ^ 2 * t ^ 2 / ∑ i, (b i - a i) ^ 2))) ∧ μ {ω | (∑ i, X i ω) / ↑n - (∑ i, ∫ ω', X i ω' ∂μ) / ↑n < -t} ≤ ENNReal.ofReal (exp (-(2 * ↑n ^ 2 * t ^ 2 / ∑ i, (b i - a i) ^ 2))) :=
-- proof
  sorry


-- created on 2026-10-23
-- updated on 2026-12-31
