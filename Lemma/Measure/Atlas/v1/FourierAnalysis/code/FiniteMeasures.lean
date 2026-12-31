import Mathlib
import Initialize.Tactic.Attr.Basic
import Def.v1.Atlas.FourierAnalysis.code.FiniteMeasures.Part2
open MeasureTheory BoundedContinuousFunction Complex MeasureTheory.Measure Filter Topology Metric FourierTransformMeasure
open Filter Topology Metric
open scoped FourierTransform
open Set ENNReal


/--
[fourierTransformBCF_apply](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/FourierAnalysis/code/FiniteMeasures.lean)
-/
@[path]
private lemma fourierTransformBCF_apply
  {μ : Measure ℝ}
  [IsFiniteMeasure μ]
  {ξ : ℝ} :
-- imply
  fourierTransformBCF μ ξ = fourierTransformMeasure μ ξ := by
-- proof
  simp [fourierTransformBCF, BoundedContinuousFunction.coe_ofNormedAddCommGroup]

/--
[eq_of_fourierTransformMeasure_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/FourierAnalysis/code/FiniteMeasures.lean)
-/
@[path]
private lemma eq_of_fourierTransformMeasure_eq
  {μ : Measure ℝ}
  [IsFiniteMeasure μ]
  {μ ν : Measure ℝ}
  [IsFiniteMeasure μ]
  [IsFiniteMeasure ν]
-- given
  (h : fourierTransformMeasure μ = fourierTransformMeasure ν) :
-- imply
  μ = ν := by
-- proof
  apply Measure.ext_of_charFun
  ext t
  have ht := congr_fun h (-t)
  simp only [fourierTransformMeasure, neg_neg] at ht
  exact ht

/--
[parseval_fubini_measure](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/FourierAnalysis/code/FiniteMeasures.lean)
-/
@[path]
private lemma parseval_fubini_measure
  {μ : Measure ℝ}
  [IsFiniteMeasure μ]
  {μ : Measure ℝ}
  {φ : SchwartzMap ℝ ℂ}
-- given
  (hμ : IsFiniteMeasure μ) :
-- imply
  ∫ ξ, φ ξ * @fourierTransformMeasure μ hμ ξ = ∫ y, schwartzFourierTransform φ y ∂μ := by
-- proof
  simp only [fourierTransformMeasure, charFun_apply_real]
  have h_pull : ∀ ξ : ℝ, φ ξ * ∫ x, exp (↑(-ξ) * ↑x * Complex.I) ∂μ =
    ∫ x, φ ξ * exp (↑(-ξ) * ↑x * Complex.I) ∂μ :=
    fun ξ => (integral_const_mul _ _).symm
  simp_rw [h_pull]
  have h_integrable : Integrable
    (fun p : ℝ × ℝ => φ p.1 * exp (↑(-p.1) * ↑p.2 * Complex.I))
    (Measure.prod volume μ) := by
    apply Integrable.mono (φ.integrable.comp_fst μ)
    · apply Continuous.aestronglyMeasurable
      apply Continuous.mul
      · exact φ.continuous.comp continuous_fst
      · apply Complex.continuous_exp.comp
        apply Continuous.mul
        · apply Continuous.mul
          · exact Complex.continuous_ofReal.comp (continuous_fst.neg)
          · exact Complex.continuous_ofReal.comp continuous_snd
        · exact continuous_const
    · apply ae_of_all
      intro ⟨ξ, x⟩
      simp only
      rw [norm_mul]
      have : ‖exp (↑(-ξ) * ↑x * Complex.I)‖ = 1 := by
        rw [Complex.norm_exp]
        simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      rw [this, mul_one]
  rw [integral_integral_swap h_integrable]
  congr 1; ext y
  simp only [schwartzFourierTransform]
  congr 1; ext ξ
  congr 1; congr 1
  push_cast; ring

/--
[mulEquiv_apply](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/FourierAnalysis/code/FiniteMeasures.lean)
-/
@[path]
private lemma mulEquiv_apply
  {μ : Measure ℝ}
  [IsFiniteMeasure μ]
  {c : ℝ}
  {x : ℝ}
-- given
  (hc : c ≠ 0) :
-- imply
  mulEquiv c hc x = c * x := by
-- proof
  simp [mulEquiv, ContinuousLinearEquiv.equivOfInverse]

variable {μ : Measure ℝ} [IsFiniteMeasure μ]
/--
[real_inner_eq_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/FourierAnalysis/code/FiniteMeasures.lean)
-/
@[path]
private lemma real_inner_eq_mul (a b : ℝ) : @inner ℝ ℝ _ a b = a * b := by
  simp [inner, mul_comm]

/--
[sft_eq_fourier_at](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/FourierAnalysis/code/FiniteMeasures.lean)
-/
@[path]
private lemma sft_eq_fourier_at
  {μ : Measure ℝ}
  [IsFiniteMeasure μ]
  {φ : SchwartzMap ℝ ℂ}
  {y : ℝ} :
-- imply
  schwartzFourierTransform φ y = (𝓕 (φ : ℝ → ℂ)) (y / (2 * Real.pi)) := by
-- proof
  simp only [schwartzFourierTransform, Real.fourier_eq']
  congr 1; ext ξ; rw [smul_eq_mul, mul_comm]; congr 1; congr 1
  simp only [real_inner_eq_mul]; push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

/--
[fourier_surjective_schwartz](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/FourierAnalysis/code/FiniteMeasures.lean)
-/
@[path]
private lemma fourier_surjective_schwartz
  {μ : Measure ℝ}
  [IsFiniteMeasure μ]
  {f : SchwartzMap ℝ ℂ} :
-- imply
  ∃ φ : SchwartzMap ℝ ℂ, ∀ y, schwartzFourierTransform φ y = f y := by
-- proof
  sorry
private lemma exists_norm_le_of_tendsto
  {μ : Measure ℝ}
  [IsFiniteMeasure μ]
  {f : ℕ → ℂ}
  {L : ℂ}
-- given
  (hf : Tendsto f atTop (𝓝 L)) :
-- imply
  ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ‖f j‖ ≤ C := by
-- proof
  have hbdd := Metric.isBounded_range_of_tendsto f hf
  rw [isBounded_range_iff] at hbdd
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨C + ‖f 0‖, add_nonneg (le_trans dist_nonneg (hC 0 0)) (norm_nonneg _), fun j => ?_⟩
  calc ‖f j‖ = dist (f j) 0 := (dist_zero_right _).symm
    _ ≤ dist (f j) (f 0) + dist (f 0) 0 := dist_triangle _ _ _
    _ = dist (f j) (f 0) + ‖f 0‖ := by rw [dist_zero_right]
    _ ≤ C + ‖f 0‖ := by linarith [hC j 0]

/--
[measureReal_eq_norm_charFun_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/FourierAnalysis/code/FiniteMeasures.lean)
-/
@[path]
private lemma measureReal_eq_norm_charFun_zero
  {μ : Measure ℝ}
  [IsFiniteMeasure μ]
  {μ : Measure ℝ}
  [IsFiniteMeasure μ] :
-- imply
  μ.real Set.univ = ‖charFun μ (0 : ℝ)‖ := by
-- proof
  rw [charFun_zero]
  simp [Complex.norm_real, abs_of_nonneg measureReal_nonneg]

/--
[schwartz_weak_convergence_of_fourierTransform_tendsto](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/FourierAnalysis/code/FiniteMeasures.lean)
-/
@[path]
private lemma schwartz_weak_convergence_of_fourierTransform_tendsto
  {μ : Measure ℝ}
  [IsFiniteMeasure μ]
  {μseq : ℕ → Measure ℝ}
  [∀ j, IsFiniteMeasure (μseq j)]
  {ν : Measure ℝ}
  [IsFiniteMeasure ν]
  {f : SchwartzMap ℝ ℂ}
-- given
  (hconv : ∀ ξ : ℝ, Tendsto (fun j => fourierTransformMeasure (μseq j) ξ) atTop (𝓝 (fourierTransformMeasure ν ξ))) :
-- imply
  Tendsto (fun j => ∫ x, f x ∂(μseq j)) atTop (𝓝 (∫ x, f x ∂ν)) := by
-- proof
  sorry
private lemma exists_smooth_bump_upper
  {a b : ℝ}
  {ε : ℝ}
-- given
  (hab : a < b)
  (hε : 0 < ε) :
-- imply
  ∃ f : ℝ → ℝ, (∀ n : ℕ, ContDiff ℝ n f) ∧ HasCompactSupport f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 1) ∧ (∀ x ∈ Icc a b, f x = 1) ∧ (∀ x, f x ≠ 0 → x ∈ Ioo (a - ε) (b + ε)) := by
-- proof
  have hrIn_pos : (0 : ℝ) < (b - a) / 2 := half_pos (sub_pos.mpr hab)
  have hrIn_lt_rOut : (b - a) / 2 < (b - a) / 2 + ε := by linarith
  let bump : ContDiffBump ((a + b) / 2 : ℝ) :=
    ⟨(b - a) / 2, (b - a) / 2 + ε, hrIn_pos, hrIn_lt_rOut⟩
  refine ⟨bump, fun n => bump.contDiff, bump.hasCompactSupport,
    fun x => bump.nonneg, fun x => bump.le_one, ?_, ?_⟩
  · intro x hx
    apply bump.one_of_mem_closedBall
    rw [Real.closedBall_eq_Icc]
    constructor <;> simp only [bump] <;> linarith [hx.1, hx.2]
  · intro x hx
    have hsup : x ∈ Function.support (bump : ℝ → ℝ) := Function.mem_support.mpr hx
    rw [bump.support_eq, Real.ball_eq_Ioo] at hsup
    constructor <;> simp only [bump] at hsup <;> linarith [hsup.1, hsup.2]

/--
[exists_smooth_bump_lower](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/FourierAnalysis/code/FiniteMeasures.lean)
-/
@[path]
private lemma exists_smooth_bump_lower
  {a b : ℝ}
  {ε : ℝ}
-- given
  (hε : 0 < ε)
  (hε_small : ε < (b - a) / 2) :
-- imply
  ∃ f : ℝ → ℝ, (∀ n : ℕ, ContDiff ℝ n f) ∧ HasCompactSupport f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 1) ∧ (∀ x ∈ Icc (a + ε) (b - ε), f x = 1) ∧ (∀ x, f x ≠ 0 → x ∈ Ioo a b) := by
-- proof
  have hrIn_pos : (0 : ℝ) < (b - a) / 2 - ε := by linarith
  have hrIn_lt_rOut : (b - a) / 2 - ε < (b - a) / 2 := by linarith
  let bump : ContDiffBump ((a + b) / 2 : ℝ) :=
    ⟨(b - a) / 2 - ε, (b - a) / 2, hrIn_pos, hrIn_lt_rOut⟩
  refine ⟨bump, fun n => bump.contDiff, bump.hasCompactSupport,
    fun x => bump.nonneg, fun x => bump.le_one, ?_, ?_⟩
  · intro x hx
    apply bump.one_of_mem_closedBall
    rw [Real.closedBall_eq_Icc]
    constructor <;> simp only [bump] <;> linarith [hx.1, hx.2]
  · intro x hx
    have hsup : x ∈ Function.support (bump : ℝ → ℝ) := Function.mem_support.mpr hx
    rw [bump.support_eq, Real.ball_eq_Ioo] at hsup
    constructor <;> simp only [bump] at hsup <;> linarith [hsup.1, hsup.2]

/--
[measure_le_ofReal_integral](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/FourierAnalysis/code/FiniteMeasures.lean)
-/
@[path]
private lemma measure_le_ofReal_integral
  {μ : Measure ℝ}
  [IsFiniteMeasure μ]
  {S : Set ℝ}
  {f : ℝ → ℝ}
-- given
  (hS : MeasurableSet S)
  (hf_nn : ∀ x, 0 ≤ f x)
  (hf_one : ∀ x ∈ S, (1 : ℝ) ≤ f x)
  (hf_int : Integrable f μ) :
-- imply
  μ S ≤ ENNReal.ofReal (∫ x, f x ∂μ) := by
-- proof
  sorry
private lemma ofReal_integral_le_measure
  {μ : Measure ℝ}
  [IsFiniteMeasure μ]
  {T : Set ℝ}
  {f : ℝ → ℝ}
-- given
  (hT : MeasurableSet T)
  (hf_nn : ∀ x, 0 ≤ f x)
  (hf_le : ∀ x, f x ≤ 1)
  (hf_supp : ∀ x, f x ≠ 0 → x ∈ T)
  (hf_int : Integrable f μ) :
-- imply
  ENNReal.ofReal (∫ x, f x ∂μ) ≤ μ T := by
-- proof
  have h_real : ∫ x, f x ∂μ ≤ μ.real T := by
    rw [show μ.real T = ∫ x, T.indicator (fun _ => (1 : ℝ)) x ∂μ from by
      rw [integral_indicator_const _ hT]; simp]
    apply integral_mono hf_int
    · exact integrable_indicator_iff hT |>.mpr (integrable_const _)
    · intro x; simp only [Set.indicator]; split_ifs with hx
      · exact hf_le x
      · exact le_antisymm (le_of_not_gt fun hpos =>
        hx (hf_supp x (ne_of_gt hpos))) (hf_nn x) |>.le
  calc ENNReal.ofReal (∫ x, f x ∂μ) ≤ ENNReal.ofReal (μ.real T) :=
    ENNReal.ofReal_le_ofReal h_real
    _ = μ T := by simp [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ T)]

/--
[limsup_measure_Ioo_le_of_weakConvergence](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/FourierAnalysis/code/FiniteMeasures.lean)
-/
@[path]
private lemma limsup_measure_Ioo_le_of_weakConvergence
  {μseq : ℕ → Measure ℝ}
  [∀ j, IsFiniteMeasure (μseq j)]
  {μ : Measure ℝ}
  [IsFiniteMeasure μ]
  {a b : ℝ}
  {ε : ℝ}
-- given
  (hweak : WeakConvergenceSmooth μseq μ)
  (hab : a < b)
  (hε : 0 < ε) :
-- imply
  atTop.limsup (fun j => (μseq j) (Ioo a b)) ≤ μ (Ioo (a - ε) (b + ε)) := by
-- proof
  sorry
private lemma measure_Ioo_le_liminf_of_weakConvergence
  {μseq : ℕ → Measure ℝ}
  [∀ j, IsFiniteMeasure (μseq j)]
  {μ : Measure ℝ}
  [IsFiniteMeasure μ]
  {a b : ℝ}
  {ε : ℝ}
-- given
  (hweak : WeakConvergenceSmooth μseq μ)
  (hε : 0 < ε)
  (hε_small : ε < (b - a) / 2) :
-- imply
  μ (Ioo (a + ε) (b - ε)) ≤ atTop.liminf (fun j => (μseq j) (Ioo a b)) := by
-- proof
  sorry
private lemma limsup_measure_Ioo_le_measure_Icc
  {μseq : ℕ → Measure ℝ}
  [∀ j, IsFiniteMeasure (μseq j)]
  {μ : Measure ℝ}
  [IsFiniteMeasure μ]
  {a b : ℝ}
-- given
  (hweak : WeakConvergenceSmooth μseq μ)
  (hab : a < b) :
-- imply
  atTop.limsup (fun j => (μseq j) (Ioo a b)) ≤ μ (Icc a b) := by
-- proof
  sorry
private lemma measure_Ioo_le_liminf_measure_Ioo
  {μseq : ℕ → Measure ℝ}
  [∀ j, IsFiniteMeasure (μseq j)]
  {μ : Measure ℝ}
  [IsFiniteMeasure μ]
  {a b : ℝ}
-- given
  (hweak : WeakConvergenceSmooth μseq μ)
  (_hab : a < b) :
-- imply
  μ (Ioo a b) ≤ atTop.liminf (fun j => (μseq j) (Ioo a b)) := by
-- proof
  sorry
private lemma tendsto_measure_Ioo_of_no_atoms
  {μseq : ℕ → Measure ℝ}
  [∀ j, IsFiniteMeasure (μseq j)]
  {μ : Measure ℝ}
  [IsFiniteMeasure μ]
  {a b : ℝ}
-- given
  (hweak : WeakConvergenceSmooth μseq μ)
  (hab : a < b)
  (ha : μ {a} = 0)
  (hb : μ {b} = 0) :
-- imply
  Tendsto (fun j => (μseq j) (Ioo a b)) atTop (𝓝 (μ (Ioo a b))) := by
-- proof
  sorry
private lemma continuous_fourierTransformMeasure_eq
  {μ : Measure ℝ}
  [IsFiniteMeasure μ] :
-- imply
  Continuous (fourierTransformMeasure μ) := by
-- proof
  apply FourierTransformMeasure.continuous_fourierTransformMeasure

/--
[norm_fourierTransformMeasure_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/FourierAnalysis/code/FiniteMeasures.lean)
-/
@[path]
private lemma norm_fourierTransformMeasure_le_eq
  {μ : Measure ℝ}
  [IsFiniteMeasure μ]
  {ξ : ℝ} :
-- imply
  ‖fourierTransformMeasure μ ξ‖ ≤ μ.real Set.univ := by
-- proof
  apply FourierTransformMeasure.norm_fourierTransformMeasure_le ξ


-- created on 2026-10-23
-- updated on 2026-12-31
