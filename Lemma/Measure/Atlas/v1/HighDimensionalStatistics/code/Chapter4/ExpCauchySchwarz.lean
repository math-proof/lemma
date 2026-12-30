module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.HighDimensionalStatistics.code.Chapter4.ExpCauchySchwarz
open MeasureTheory Real Filter
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[exp_cauchy_schwarz_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter4/ExpCauchySchwarz.lean)
-/
@[path]
private lemma main
  [MeasurableSpace Ω]
  {μ : Measure Ω}
  [IsProbabilityMeasure μ]
  {A B : Ω → ℝ}
  {s : ℝ}
-- given
  (hA_int : Integrable (fun ω => Real.exp (s * A ω)) μ)
  (hB_int : Integrable (fun ω => Real.exp (-s * B ω)) μ) :
-- imply
  ∫ ω, Real.exp (s / 2 * (A ω - B ω)) ∂μ ≤ √((∫ ω, Real.exp (s * A ω) ∂μ) * (∫ ω, Real.exp (-s * B ω) ∂μ)) := by
-- proof
  have hA_meas : AEStronglyMeasurable (fun ω => exp (s / 2 * A ω)) μ := by
    have : (fun ω => exp (s / 2 * A ω)) = (fun ω => √(exp (s * A ω))) := by
      ext ω; rw [Real.sqrt_eq_rpow, ← exp_mul]; ring_nf
    rw [this]
    exact continuous_sqrt.comp_aestronglyMeasurable hA_int.aestronglyMeasurable
  have hB_meas : AEStronglyMeasurable (fun ω => exp (-(s / 2) * B ω)) μ := by
    have : (fun ω => exp (-(s / 2) * B ω)) = (fun ω => √(exp (-s * B ω))) := by
      ext ω; rw [Real.sqrt_eq_rpow, ← exp_mul]; ring_nf
    rw [this]
    exact continuous_sqrt.comp_aestronglyMeasurable hB_int.aestronglyMeasurable
  have lhs_eq : (fun ω => exp (s / 2 * (A ω - B ω))) =
    (fun ω => exp (s / 2 * A ω) * exp (-(s / 2) * B ω)) := by
    ext ω; rw [← exp_add]; congr 1; ring
  rw [lhs_eq]
  have two_eq : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hfmemLp : MemLp (fun ω => exp (s / 2 * A ω)) (ENNReal.ofReal 2) μ := by
    rw [two_eq, memLp_two_iff_integrable_sq hA_meas]
    convert hA_int using 1
    ext x; rw [pow_succ, pow_one, ← exp_add]; ring_nf
  have hgmemLp : MemLp (fun ω => exp (-(s / 2) * B ω)) (ENNReal.ofReal 2) μ := by
    rw [two_eq, memLp_two_iff_integrable_sq hB_meas]
    convert hB_int using 1
    ext x; rw [pow_succ, pow_one, ← exp_add]; ring_nf
  have holder := integral_mul_le_Lp_mul_Lq_of_nonneg
    (show HolderConjugate (2 : ℝ) 2 from by rw [Real.holderConjugate_iff]; norm_num)
    (ae_of_all _ fun ω => le_of_lt (exp_pos _))
    (ae_of_all _ fun ω => le_of_lt (exp_pos _))
    hfmemLp hgmemLp
  have sq_f : (fun a => exp (s / 2 * A a) ^ (2 : ℝ)) = (fun a => exp (s * A a)) := by
    ext x; rw [← exp_mul]; congr 1; ring
  have sq_g : (fun a => exp (-(s / 2) * B a) ^ (2 : ℝ)) = (fun a => exp (-s * B a)) := by
    ext x; rw [← exp_mul]; congr 1; ring
  rw [sq_f, sq_g] at holder
  calc ∫ ω, exp (s / 2 * A ω) * exp (-(s / 2) * B ω) ∂μ
    ≤ (∫ a, exp (s * A a) ∂μ) ^ ((1 : ℝ) / 2) *
      (∫ a, exp (-s * B a) ∂μ) ^ ((1 : ℝ) / 2) := holder
    _ = √(∫ a, exp (s * A a) ∂μ) *
      √(∫ a, exp (-s * B a) ∂μ) := by
      simp_rw [Real.sqrt_eq_rpow]
    _ = √((∫ ω, exp (s * A ω) ∂μ) * (∫ ω, exp (-s * B ω) ∂μ)) := by
      rw [← Real.sqrt_mul (integral_nonneg fun ω => le_of_lt (exp_pos _))]


-- created on 2026-10-23
-- updated on 2026-12-30