import Mathlib
import Initialize.Tactic.Attr.Basic
import Def.v1.Atlas.FourierAnalysis.code.FiniteMeasures.Part2
open MeasureTheory BoundedContinuousFunction Complex MeasureTheory.Measure Filter Topology Metric FourierTransformMeasure Real
open scoped FourierTransform
open Set ENNReal


/--
[fourierTransformBCF_apply](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/FourierAnalysis/code/FiniteMeasures.lean)
-/
@[path]
private lemma main
  {μ : Measure ℝ} [IsFiniteMeasure μ]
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
  {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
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
  {μ : Measure ℝ} [IsFiniteMeasure μ]
  {φ : SchwartzMap ℝ ℂ} :
-- imply
  ∫ ξ, φ ξ * fourierTransformMeasure μ ξ = ∫ y, schwartzFourierTransform φ y ∂μ := by
-- proof
  simp only [fourierTransformMeasure, charFun_apply_real]
  have h_pull : ∀ ξ : ℝ, φ ξ * ∫ x, exp (↑(-ξ) * ↑x * I) ∂μ =
    ∫ x, φ ξ * exp (↑(-ξ) * ↑x * I) ∂μ :=
    fun ξ => (integral_const_mul _ _).symm
  simp_rw [h_pull]
  have h_integrable : Integrable
    (fun p : ℝ × ℝ => φ p.1 * exp (↑(-p.1) * ↑p.2 * I))
    (Measure.prod volume μ) := by
    apply Integrable.mono (φ.integrable.comp_fst μ)
    ·
      apply Continuous.aestronglyMeasurable
      apply Continuous.mul
      · exact φ.continuous.comp continuous_fst
      ·
        apply Complex.continuous_exp.comp
        apply Continuous.mul
        ·
          apply Continuous.mul
          · exact Complex.continuous_ofReal.comp continuous_fst.neg
          · exact Complex.continuous_ofReal.comp continuous_snd
        · exact continuous_const
    ·
      apply ae_of_all
      intro ⟨ξ, x⟩
      simp only
      rw [norm_mul]
      have h_norm : ‖exp (↑(-ξ) * ↑x * I)‖ = 1 := by
        rw [Complex.norm_exp]
        simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      rw [h_norm, mul_one]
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
  {c x : ℝ}
-- given
  (h_c : c ≠ 0) :
-- imply
  mulEquiv c h_c x = c * x := by
-- proof
  simp [mulEquiv, ContinuousLinearEquiv.equivOfInverse]

/--
[real_inner_eq_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/FourierAnalysis/code/FiniteMeasures.lean)
-/
@[path]
private lemma real_inner_eq_mul
-- given
  (a b : ℝ) :
-- imply
  inner (𝕜 := ℝ) a b = a * b := by
-- proof
  simp [inner, mul_comm]

/--
[sft_eq_fourier_at](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/FourierAnalysis/code/FiniteMeasures.lean)
-/
@[path]
private lemma sft_eq_fourier_at
  {φ : SchwartzMap ℝ ℂ}
  {y : ℝ} :
-- imply
  schwartzFourierTransform φ y = (𝓕 (φ : ℝ → ℂ)) (y / (2 * π)) := by
-- proof
  simp only [schwartzFourierTransform, Real.fourier_eq']
  congr 1; ext ξ; rw [smul_eq_mul, mul_comm]; congr 1; congr 1
  simp only [real_inner_eq_mul]; push_cast
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

/--
[fourier_surjective_schwartz](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/FourierAnalysis/code/FiniteMeasures.lean)
-/
@[path]
private lemma fourier_surjective_schwartz
  {f : SchwartzMap ℝ ℂ} :
-- imply
  ∃ φ : SchwartzMap ℝ ℂ, ∀ y, schwartzFourierTransform φ y = f y := by
-- proof
  have h2pi : (2 * π) ≠ 0 := by positivity
  let scale := mulEquiv (2 * π) h2pi
  let g : SchwartzMap ℝ ℂ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scale f
  let φ : SchwartzMap ℝ ℂ := 𝓕⁻ g
  refine ⟨φ, fun y => ?_⟩
  rw [sft_eq_fourier_at, ← SchwartzMap.fourier_coe]
  have h_inv : 𝓕 φ = g := FourierInvPair.fourier_fourierInv_eq g
  change (𝓕 φ : SchwartzMap ℝ ℂ) (y / (2 * π)) = f y
  rw [h_inv]
  show g (y / (2 * π)) = f y
  simp only [g, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]
  congr 1
  rw [mulEquiv_apply]
  field_simp

private lemma exists_norm_le_of_tendsto
  {f : ℕ → ℂ}
  {L : ℂ}
-- given
  (h_f : Tendsto f atTop (𝓝 L)) :
-- imply
  ∃ C : ℝ, C ≥ 0 ∧ ∀ j, ‖f j‖ ≤ C := by
-- proof
  have hbdd := Metric.isBounded_range_of_tendsto f h_f
  rw [isBounded_range_iff] at hbdd
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨C + ‖f 0‖, add_nonneg (le_trans dist_nonneg (hC 0 0)) (norm_nonneg _), fun j => ?_⟩
  calc
    _ = dist (f j) 0 := (dist_zero_right _).symm
    _ ≤ dist (f j) (f 0) + dist (f 0) 0 := dist_triangle _ _ _
    _ = dist (f j) (f 0) + ‖f 0‖ := by rw [dist_zero_right]
    _ ≤ C + ‖f 0‖ := by linarith [hC j 0]

/--
[measureReal_eq_norm_charFun_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/FourierAnalysis/code/FiniteMeasures.lean)
-/
@[path]
private lemma measureReal_eq_norm_charFun_zero
  {μ : Measure ℝ} [IsFiniteMeasure μ] :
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
  {μ' : ℕ → Measure ℝ} [∀ j, IsFiniteMeasure (μ' j)]
  {ν : Measure ℝ} [IsFiniteMeasure ν]
  {f : SchwartzMap ℝ ℂ}
-- given
  (h_conv : ∀ ξ : ℝ, Tendsto (fun j => fourierTransformMeasure (μ' j) ξ) atTop (𝓝 (fourierTransformMeasure ν ξ))) :
-- imply
  Tendsto (fun j => ∫ x, f x ∂(μ' j)) atTop (𝓝 (∫ x, f x ∂ν)) := by
-- proof
  obtain ⟨φ, hφ⟩ := fourier_surjective_schwartz (f := f)
  have h_eq_j : ∀ j, ∫ x, f x ∂(μ' j) =
    ∫ ξ, φ ξ * fourierTransformMeasure (μ' j) ξ := by
    intro j
    rw [parseval_fubini_measure (μ := μ' j) (φ := φ)]
    congr 1; ext y; exact (hφ y).symm
  have h_eq_ν : ∫ x, f x ∂ν = ∫ ξ, φ ξ * fourierTransformMeasure ν ξ := by
    rw [parseval_fubini_measure (μ := ν) (φ := φ)]
    congr 1; ext y; exact (hφ y).symm
  simp_rw [h_eq_j, h_eq_ν]
  have h0 := h_conv 0
  simp only [fourierTransformMeasure, neg_zero] at h0
  obtain ⟨C, _, hC_bound⟩ := exists_norm_le_of_tendsto h0
  have h_ftm_bound : ∀ j ξ, ‖fourierTransformMeasure (μ' j) ξ‖ ≤ C := by
    intro j ξ
    calc
      _ = ‖charFun (μ' j) (-ξ)‖ := rfl
      _ ≤ (μ' j).real Set.univ := norm_charFun_le (-ξ)
      _ = ‖charFun (μ' j) (0 : ℝ)‖ := measureReal_eq_norm_charFun_zero (μ := μ' j)
      _ ≤ C := hC_bound j
  apply tendsto_integral_of_dominated_convergence (fun ξ => C * ‖φ ξ‖)
  ·
    intro j
    exact (φ.continuous.mul (continuous_charFun.comp continuous_neg)).aestronglyMeasurable
  · exact φ.integrable.norm.const_mul C
  ·
    intro j
    apply ae_of_all
    intro ξ
    calc
      _ = ‖φ ξ‖ * ‖fourierTransformMeasure (μ' j) ξ‖ := norm_mul _ _
      _ ≤ ‖φ ξ‖ * C := mul_le_mul_of_nonneg_left (h_ftm_bound j ξ) (norm_nonneg _)
      _ = C * ‖φ ξ‖ := mul_comm _ _
  ·
    apply ae_of_all
    intro ξ
    exact (h_conv ξ).const_mul (φ ξ)

private lemma exists_smooth_bump_upper
  {a b ε : ℝ}
-- given
  (h_ab : a < b)
  (h_ε : ε > 0) :
-- imply
  ∃ f : ℝ → ℝ, (∀ n : ℕ, ContDiff ℝ n f) ∧ HasCompactSupport f ∧ (∀ x, f x ≥ 0) ∧ (∀ x, f x ≤ 1) ∧ (∀ x ∈ Icc a b, f x = 1) ∧ (∀ x, f x ≠ 0 → x ∈ Ioo (a - ε) (b + ε)) := by
-- proof
  have hrIn_pos : (0 : ℝ) < (b - a) / 2 := half_pos (sub_pos.mpr h_ab)
  have hrIn_lt_rOut : (b - a) / 2 < (b - a) / 2 + ε := by linarith [h_ε]
  let bump : ContDiffBump ((a + b) / 2 : ℝ) :=
    ⟨(b - a) / 2, (b - a) / 2 + ε, hrIn_pos, hrIn_lt_rOut⟩
  refine ⟨bump, fun n => bump.contDiff, bump.hasCompactSupport,
    fun x => bump.nonneg, fun x => bump.le_one, ?_, ?_⟩
  ·
    intro x hx
    apply bump.one_of_mem_closedBall
    rw [Real.closedBall_eq_Icc]
    constructor <;> simp only [bump] <;> linarith [hx.1, hx.2]
  ·
    intro x hx
    have hsup : x ∈ Function.support (bump : ℝ → ℝ) := Function.mem_support.mpr hx
    rw [bump.support_eq, Real.ball_eq_Ioo] at hsup
    constructor <;> simp only [bump] at hsup <;> linarith [hsup.1, hsup.2]

/--
[exists_smooth_bump_lower](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/FourierAnalysis/code/FiniteMeasures.lean)
-/
@[path]
private lemma exists_smooth_bump_lower
  {a b ε : ℝ}
-- given
  (h_ε : ε > 0)
  (h_ε_small : ε < (b - a) / 2) :
-- imply
  ∃ f : ℝ → ℝ, (∀ n : ℕ, ContDiff ℝ n f) ∧ HasCompactSupport f ∧ (∀ x, f x ≥ 0) ∧ (∀ x, f x ≤ 1) ∧ (∀ x ∈ Icc (a + ε) (b - ε), f x = 1) ∧ (∀ x, f x ≠ 0 → x ∈ Ioo a b) := by
-- proof
  have hrIn_pos : (0 : ℝ) < (b - a) / 2 - ε := by linarith [h_ε_small]
  have hrIn_lt_rOut : (b - a) / 2 - ε < (b - a) / 2 := by linarith [h_ε]
  let bump : ContDiffBump ((a + b) / 2 : ℝ) :=
    ⟨(b - a) / 2 - ε, (b - a) / 2, hrIn_pos, hrIn_lt_rOut⟩
  refine ⟨bump, fun n => bump.contDiff, bump.hasCompactSupport,
    fun x => bump.nonneg, fun x => bump.le_one, ?_, ?_⟩
  ·
    intro x hx
    apply bump.one_of_mem_closedBall
    rw [Real.closedBall_eq_Icc]
    constructor <;> simp only [bump] <;> linarith [hx.1, hx.2]
  ·
    intro x hx
    have hsup : x ∈ Function.support (bump : ℝ → ℝ) := Function.mem_support.mpr hx
    rw [bump.support_eq, Real.ball_eq_Ioo] at hsup
    constructor <;> simp only [bump] at hsup <;> linarith [hsup.1, hsup.2]

/--
[measure_le_ofReal_integral](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/FourierAnalysis/code/FiniteMeasures.lean)
-/
@[path]
private lemma measure_le_ofReal_integral
  {μ : Measure ℝ} [IsFiniteMeasure μ]
  {S : Set ℝ}
  {f : ℝ → ℝ}
-- given
  (h_S : MeasurableSet S)
  (h_nn : ∀ x, f x ≥ 0)
  (h_one : ∀ x ∈ S, (1 : ℝ) ≤ f x)
  (h_int : Integrable f μ) :
-- imply
  μ S ≤ ENNReal.ofReal (∫ x, f x ∂μ) := by
-- proof
  have h_real : μ.real S ≤ ∫ x, f x ∂μ := by
    rw [show μ.real S = ∫ x, S.indicator (fun _ => (1 : ℝ)) x ∂μ by
      rw [integral_indicator_const _ h_S]; simp]
    apply integral_mono
    · exact integrable_indicator_iff h_S |>.mpr (integrable_const _)
    · exact h_int
    ·
      intro x
      simp only [Set.indicator]
      split_ifs with hx
      · exact h_one x hx
      · exact h_nn x
  calc
    _ = ENNReal.ofReal (μ.real S) := by
      simp [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ S)]
    _ ≤ ENNReal.ofReal (∫ x, f x ∂μ) := ENNReal.ofReal_le_ofReal h_real

private lemma ofReal_integral_le_measure
  {μ : Measure ℝ} [IsFiniteMeasure μ]
  {T : Set ℝ}
  {f : ℝ → ℝ}
-- given
  (h_T : MeasurableSet T)
  (h_nn : ∀ x, f x ≥ 0)
  (h_le : ∀ x, f x ≤ 1)
  (h_supp : ∀ x, f x ≠ 0 → x ∈ T)
  (h_int : Integrable f μ) :
-- imply
  ENNReal.ofReal (∫ x, f x ∂μ) ≤ μ T := by
-- proof
  have h_real : ∫ x, f x ∂μ ≤ μ.real T := by
    rw [show μ.real T = ∫ x, T.indicator (fun _ => (1 : ℝ)) x ∂μ by
      rw [integral_indicator_const _ h_T]; simp]
    apply integral_mono h_int
    · exact integrable_indicator_iff h_T |>.mpr (integrable_const _)
    ·
      intro x
      simp only [Set.indicator]
      split_ifs with hx
      · exact h_le x
      · exact le_antisymm (le_of_not_gt fun hpos =>
        hx (h_supp x (ne_of_gt hpos))) (h_nn x) |>.le
  calc
    _ ≤ ENNReal.ofReal (μ.real T) := ENNReal.ofReal_le_ofReal h_real
    _ = μ T := by simp [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ T)]

/--
[limsup_measure_Ioo_le_of_weakConvergence](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/FourierAnalysis/code/FiniteMeasures.lean)
-/
@[path]
private lemma limsup_measure_Ioo_le_of_weakConvergence
  {μ' : ℕ → Measure ℝ} [∀ j, IsFiniteMeasure (μ' j)]
  {μ : Measure ℝ} [IsFiniteMeasure μ]
  {a b ε : ℝ}
-- given
  (h_weak : WeakConvergenceSmooth μ' μ)
  (h_ab : a < b)
  (h_ε : ε > 0) :
-- imply
  atTop.limsup (fun j => (μ' j) (Ioo a b)) ≤ μ (Ioo (a - ε) (b + ε)) := by
-- proof
  obtain ⟨φ, hφ_smooth, hφ_supp, hφ_nn, hφ_le, hφ_one, hφ_support⟩ :=
    exists_smooth_bump_upper h_ab h_ε
  have hφ_cont : Continuous φ := (hφ_smooth 0).continuous
  have hφ_int : ∀ ν : Measure ℝ, [IsFiniteMeasure ν] → Integrable φ ν :=
    fun ν _ => hφ_cont.integrable_of_hasCompactSupport hφ_supp
  have h_tendsto_ennreal : Tendsto (fun j => ENNReal.ofReal (∫ x, φ x ∂(μ' j)))
    atTop (𝓝 (ENNReal.ofReal (∫ x, φ x ∂μ))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h_weak φ hφ_smooth hφ_supp)
  calc
    _ ≤ atTop.limsup (fun j => ENNReal.ofReal (∫ x, φ x ∂(μ' j))) := by
      apply limsup_le_limsup (hv := ⟨⊤, Eventually.of_forall fun _ => le_top⟩)
      exact .of_forall fun j => measure_le_ofReal_integral measurableSet_Ioo hφ_nn
        (fun x hx => by rw [hφ_one x (Ioo_subset_Icc_self hx)]) (hφ_int (μ' j))
    _ = ENNReal.ofReal (∫ x, φ x ∂μ) := h_tendsto_ennreal.limsup_eq
    _ ≤ μ (Ioo (a - ε) (b + ε)) :=
      ofReal_integral_le_measure measurableSet_Ioo hφ_nn hφ_le hφ_support (hφ_int μ)

/--
[measure_Ioo_le_liminf_of_weakConvergence](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/FourierAnalysis/code/FiniteMeasures.lean)
-/
@[path]
private lemma measure_Ioo_le_liminf_of_weakConvergence
  {μ' : ℕ → Measure ℝ} [∀ j, IsFiniteMeasure (μ' j)]
  {μ : Measure ℝ} [IsFiniteMeasure μ]
  {a b ε : ℝ}
-- given
  (h_weak : WeakConvergenceSmooth μ' μ)
  (h_ε : ε > 0)
  (h_ε_small : ε < (b - a) / 2) :
-- imply
  μ (Ioo (a + ε) (b - ε)) ≤ atTop.liminf (fun j => (μ' j) (Ioo a b)) := by
-- proof
  obtain ⟨φ, hφ_smooth, hφ_supp, hφ_nn, hφ_le, hφ_one, hφ_support⟩ :=
    exists_smooth_bump_lower h_ε h_ε_small
  have hφ_cont : Continuous φ := (hφ_smooth 0).continuous
  have hφ_int : ∀ ν : Measure ℝ, [IsFiniteMeasure ν] → Integrable φ ν :=
    fun ν _ => hφ_cont.integrable_of_hasCompactSupport hφ_supp
  have h_tendsto_ennreal : Tendsto (fun j => ENNReal.ofReal (∫ x, φ x ∂(μ' j)))
    atTop (𝓝 (ENNReal.ofReal (∫ x, φ x ∂μ))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h_weak φ hφ_smooth hφ_supp)
  calc
    _ ≤ ENNReal.ofReal (∫ x, φ x ∂μ) :=
      measure_le_ofReal_integral measurableSet_Ioo hφ_nn
        (fun x hx => by rw [hφ_one x (Ioo_subset_Icc_self hx)]) (hφ_int μ)
    _ = atTop.liminf (fun j => ENNReal.ofReal (∫ x, φ x ∂(μ' j))) :=
      h_tendsto_ennreal.liminf_eq.symm
    _ ≤ atTop.liminf (fun j => (μ' j) (Ioo a b)) := by
      apply liminf_le_liminf (hu := ⟨⊤, fun a _ => le_top⟩)
        (hv := ⟨⊥, Eventually.of_forall fun _ => bot_le⟩)
      exact .of_forall fun j => ofReal_integral_le_measure measurableSet_Ioo hφ_nn hφ_le hφ_support (hφ_int (μ' j))

private lemma limsup_measure_Ioo_le_measure_Icc
  {μ' : ℕ → Measure ℝ} [∀ j, IsFiniteMeasure (μ' j)]
  {μ : Measure ℝ} [IsFiniteMeasure μ]
  {a b : ℝ}
-- given
  (h_weak : WeakConvergenceSmooth μ' μ)
  (h_ab : a < b) :
-- imply
  atTop.limsup (fun j => (μ' j) (Ioo a b)) ≤ μ (Icc a b) := by
-- proof
  have h_bound : ∀ n : ℕ, atTop.limsup (fun j => (μ' j) (Ioo a b)) ≤
    μ (Ioo (a - 1 / (↑n + 1)) (b + 1 / (↑n + 1))) :=
    fun n => limsup_measure_Ioo_le_of_weakConvergence h_weak h_ab (by positivity)
  have h_inter : (⋂ n : ℕ, Ioo (a - 1 / (↑n + 1)) (b + 1 / (↑n + 1))) = Icc a b := by
    ext x; simp only [mem_iInter, mem_Ioo, mem_Icc]
    constructor
    ·
      intro h
      constructor
      ·
        by_contra hlt
        have hax : 0 < a - x := by linarith
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (a - x))
        have h1 : 1 / (↑n + 1) < a - x := by
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ↑n + 1)]
          have : 1 / (a - x) < ↑n + 1 := lt_trans hn (by linarith)
          rw [div_lt_iff₀ hax] at this
          linarith [mul_comm (a - x) (↑n + 1)]
        linarith [(h n).1]
      ·
        by_contra hlt
        have hxb : 0 < x - b := by linarith
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (x - b))
        have h1 : 1 / (↑n + 1) < x - b := by
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ↑n + 1)]
          have : 1 / (x - b) < ↑n + 1 := lt_trans hn (by linarith)
          rw [div_lt_iff₀ hxb] at this
          linarith [mul_comm (x - b) (↑n + 1)]
        linarith [(h n).2]
    ·
      intro ⟨hxa, hxb⟩ n
      have h_pos : (0 : ℝ) < 1 / (↑n + 1) := by positivity
      exact ⟨by linarith, by linarith⟩
  have h_anti : Antitone (fun n : ℕ => Ioo (a - 1 / (↑n + 1)) (b + 1 / (↑n + 1))) := by
    intro m n hmn
    apply Ioo_subset_Ioo <;> gcongr
  have h_meas : ∀ n : ℕ, NullMeasurableSet (Ioo (a - 1 / (↑n + 1)) (b + 1 / (↑n + 1))) μ :=
    fun n => measurableSet_Ioo.nullMeasurableSet
  have h_fin : ∃ n : ℕ, μ (Ioo (a - 1 / (↑n + 1)) (b + 1 / (↑n + 1))) ≠ ⊤ :=
    ⟨0, measure_ne_top μ _⟩
  have h_tendsto := tendsto_measure_iInter_atTop h_meas h_anti h_fin
  simp only [h_inter] at h_tendsto
  exact ge_of_tendsto h_tendsto (.of_forall h_bound)

private lemma measure_Ioo_le_liminf_measure_Ioo
  {μ' : ℕ → Measure ℝ} [∀ j, IsFiniteMeasure (μ' j)]
  {μ : Measure ℝ} [IsFiniteMeasure μ]
  {a b : ℝ}
-- given
  (h_weak : WeakConvergenceSmooth μ' μ) :
-- imply
  μ (Ioo a b) ≤ atTop.liminf (fun j => (μ' j) (Ioo a b)) := by
-- proof
  let S (n : ℕ) : Set ℝ := Ioo (a + 1 / (↑n + 1)) (b - 1 / (↑n + 1))
  have hS_mono : Monotone S := by
    intro m n hmn
    apply Ioo_subset_Ioo <;> gcongr
  have h_union : Ioo a b = ⋃ n, S n := by
    ext x; simp only [S, mem_Ioo, mem_iUnion]
    constructor
    ·
      intro ⟨hxa, hxb⟩
      have hδ : 0 < min (x - a) (b - x) := lt_min (sub_pos.mpr hxa) (sub_pos.mpr hxb)
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / min (x - a) (b - x))
      have key : 1 / (↑n + 1) < min (x - a) (b - x) := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ↑n + 1)]
        have : 1 / min (x - a) (b - x) < ↑n + 1 := lt_trans hn (by linarith)
        rw [div_lt_iff₀ hδ] at this
        linarith [mul_comm (min (x - a) (b - x)) (↑n + 1)]
      exact ⟨n, by linarith [min_le_left (x - a) (b - x)], by linarith [min_le_right (x - a) (b - x)]⟩
    ·
      intro ⟨n, hxa, hxb⟩
      have h_pos : (0 : ℝ) < 1 / (↑n + 1) := by positivity
      exact ⟨by linarith, by linarith⟩
  have h_sup : μ (Ioo a b) = ⨆ n, μ (S n) := by
    simpa [h_union] using hS_mono.measure_iUnion
  rw [h_sup]
  apply iSup_le
  intro n
  obtain h_small | h_small := lt_or_ge (1 / ((n : ℝ) + 1)) ((b - a) / 2)
  ·
    exact measure_Ioo_le_liminf_of_weakConvergence h_weak (by positivity) h_small
  ·
    have : S n = ∅ := Ioo_eq_empty (by linarith)
    simp [this]

/--
[tendsto_measure_Ioo_of_no_atoms](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/FourierAnalysis/code/FiniteMeasures.lean)
-/
@[path]
private lemma tendsto_measure_Ioo_of_no_atoms
  {μ' : ℕ → Measure ℝ} [∀ j, IsFiniteMeasure (μ' j)]
  {μ : Measure ℝ} [IsFiniteMeasure μ]
  {a b : ℝ}
-- given
  (h_weak : WeakConvergenceSmooth μ' μ)
  (h_ab : a < b)
  (h_a : μ {a} = 0)
  (h_b : μ {b} = 0) :
-- imply
  Tendsto (fun j => (μ' j) (Ioo a b)) atTop (𝓝 (μ (Ioo a b))) := by
-- proof
  have h_Icc_eq : μ (Icc a b) = μ (Ioo a b) := by
    apply le_antisymm
    ·
      calc
        _ ≤ μ (Ioo a b ∪ {a} ∪ {b}) := by
          apply measure_mono
          intro x ⟨hxa, hxb⟩
          obtain rfl | hxa' := eq_or_lt_of_le hxa
          · exact Or.inl (Or.inr rfl)
          ·
            obtain rfl | hxb' := eq_or_lt_of_le hxb
            · exact Or.inr rfl
            · exact Or.inl (Or.inl ⟨hxa', hxb'⟩)
        _ ≤ μ (Ioo a b ∪ {a}) + μ {b} := measure_union_le _ _
        _ ≤ μ (Ioo a b) + μ {a} + μ {b} := by
          gcongr
          exact measure_union_le _ _
        _ = μ (Ioo a b) := by rw [h_a, h_b, add_zero, add_zero]
    · exact measure_mono Ioo_subset_Icc_self
  refine tendsto_of_le_liminf_of_limsup_le
    (measure_Ioo_le_liminf_measure_Ioo (μ' := μ') (μ := μ) h_weak) ?_
  calc
    _ ≤ μ (Icc a b) := limsup_measure_Ioo_le_measure_Icc (μ' := μ') (μ := μ) h_weak h_ab
    _ = μ (Ioo a b) := h_Icc_eq

/--
[continuous_fourierTransformMeasure](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/FourierAnalysis/code/FiniteMeasures.lean)
-/
@[path]
private lemma continuous_fourierTransformMeasure_eq
  {μ : Measure ℝ} [IsFiniteMeasure μ] :
-- imply
  Continuous (fourierTransformMeasure μ) := by
-- proof
  apply FourierTransformMeasure.continuous_fourierTransformMeasure

/--
[norm_fourierTransformMeasure_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/FourierAnalysis/code/FiniteMeasures.lean)
-/
@[path]
private lemma norm_fourierTransformMeasure_le_eq
  {μ : Measure ℝ} [IsFiniteMeasure μ]
  {ξ : ℝ} :
-- imply
  ‖fourierTransformMeasure μ ξ‖ ≤ μ.real Set.univ := by
-- proof
  apply FourierTransformMeasure.norm_fourierTransformMeasure_le ξ


-- created on 2026-10-23
-- updated on 2027-01-01
