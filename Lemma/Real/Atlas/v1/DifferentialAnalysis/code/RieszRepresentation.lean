module
import Mathlib
import Initialize.Tactic.Attr.Basic
import Def.v1.Atlas.DifferentialAnalysis.code.RieszRepresentation
import Lemma.Real.Atlas.v1.DifferentialAnalysis.code.JordanDecomposition
open MeasureTheory Set TopologicalSpace CompactlySupported Measure Filter BoundedContinuousFunction CompactlySupportedContinuousMap RieszRepresentation
open scoped ZeroAtInfty ENNReal BoundedContinuousFunction CompactlySupported


/--
[c0_approx_by_cc](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/RieszRepresentation.lean)
-/
@[path]
private lemma main
  [MetricSpace X]
  [LocallyCompactSpace X]
  {f : C₀(X, ℝ)}
  {ε : ℝ}
-- given
  (hε : ε > 0) :
-- imply
  ∃ g : C_c(X, ℝ), ‖f - (g : C₀(X, ℝ))‖ ≤ ε := by
-- proof
  have hf := f.zero_at_infty'
  rw [Metric.tendsto_nhds] at hf
  have hev := hf ε hε
  rw [Filter.hasBasis_cocompact.eventually_iff] at hev
  obtain ⟨K, hK, hKf⟩ := hev
  obtain ⟨χ, hχ1, _, hχsupp, hχ01⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (Set.disjoint_empty K)
  let gfun : C(X, ℝ) := χ * f.toContinuousMap
  have gsupp : HasCompactSupport gfun := HasCompactSupport.mul_right hχsupp
  let g : C_c(X, ℝ) := ⟨gfun, gsupp⟩
  use g
  rw [show ‖f - (g : C₀(X, ℝ))‖ = ‖(f - (g : C₀(X, ℝ))).toBCF‖ from rfl]
  rw [BoundedContinuousFunction.norm_le (le_of_lt hε)]
  intro x
  simp only [Real.norm_eq_abs]
  have hval : (f - (g : C₀(X, ℝ))).toBCF x = f x - χ x * f x := rfl
  rw [hval]
  if hx : x ∈ K then
    have hχx : χ x = 1 := by simpa using hχ1 hx
    rw [hχx, one_mul, sub_self, abs_zero]
    exact le_of_lt hε
  else
    have hfx : |f x| < ε := by
      have := hKf hx
      change dist (f x) 0 < ε at this
      simpa only [Real.dist_0_eq_abs] using this
    have hfac : |f x - χ x * f x| = |f x| * |1 - χ x| := by
      rw [show f x - χ x * f x = f x * (1 - χ x) by ring, abs_mul]
    rw [hfac]
    calc
      _ ≤ |f x| * 1 := by
        gcongr
        rw [abs_le]
        exact ⟨by linarith [(hχ01 x).2], by linarith [(hχ01 x).1]⟩
      _ = |f x| := mul_one _
      _ ≤ ε := le_of_lt hfx
noncomputable section


/--
[riesz_uniqueness](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/RieszRepresentation.lean)
-/
@[path]
private lemma riesz_uniqueness
  [MetricSpace X]
  [LocallyCompactSpace X]
  [MeasurableSpace X]
  [BorelSpace X]
  {μ₁ μ₂ ν₃ ν₄ : Measure X} [IsFiniteMeasure μ₁] [μ₁.Regular] [IsFiniteMeasure μ₂] [μ₂.Regular] [IsFiniteMeasure ν₃] [ν₃.Regular] [IsFiniteMeasure ν₄] [ν₄.Regular]
  {E : Set X}
-- given
  (h : ∀ f : ZeroAtInftyContinuousMap X ℝ, ∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂ = ∫ x, f x ∂ν₃ - ∫ x, f x ∂ν₄) :
-- imply
  μ₁.real E - μ₂.real E = ν₃.real E - ν₄.real E := by
-- proof
  have hCc : ∀ f : C_c(X, ℝ), ∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂ =
    ∫ x, f x ∂ν₃ - ∫ x, f x ∂ν₄ := fun f => h (f : C₀(X, ℝ))
  have hsum : ∀ f : C_c(X, ℝ), ∫ x, f x ∂(μ₁ + ν₄) = ∫ x, f x ∂(μ₂ + ν₃) := by
    intro f
    rw [integral_add_measure f.integrable f.integrable,
      integral_add_measure f.integrable f.integrable]
    linarith [hCc f]
  have : IsFiniteMeasure (μ₁ + ν₄) := isFiniteMeasureAdd
  have : IsFiniteMeasure (μ₂ + ν₃) := isFiniteMeasureAdd
  have : μ₁.InnerRegular := inferInstance
  have : ν₄.InnerRegular := inferInstance
  have : μ₂.InnerRegular := inferInstance
  have : ν₃.InnerRegular := inferInstance
  have : (μ₁ + ν₄).Regular := inferInstance
  have : (μ₂ + ν₃).Regular := inferInstance
  have heq : μ₁ + ν₄ = μ₂ + ν₃ :=
    Measure.ext_of_integral_eq_on_compactlySupported hsum
  have h1 : (μ₁ + ν₄) E = (μ₂ + ν₃) E := congr_arg (· E) heq
  simp only [Measure.coe_add, Pi.add_apply] at h1
  rw [Measure.real, Measure.real, Measure.real, Measure.real]
  have := congr_arg ENNReal.toReal h1
  rw [ENNReal.toReal_add (measure_ne_top μ₁ E) (measure_ne_top ν₄ E),
    ENNReal.toReal_add (measure_ne_top μ₂ E) (measure_ne_top ν₃ E)] at this
  linarith

/--
[rieszMeasure_finite_of_positive_CLF](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/RieszRepresentation.lean)
-/
@[path]
private lemma rieszMeasure_finite_of_positive_CLF
  [MetricSpace X]
  [LocallyCompactSpace X]
  [MeasurableSpace X]
  [BorelSpace X]
  {u : ZeroAtInftyContinuousMap X ℝ →L[ℝ] ℝ}
-- given
  (hu : ContinuousFunctions.IsPositiveFunctional u) :
-- imply
  IsFiniteMeasure (RealRMK.rieszMeasure (restrictPositiveCLFToCc u hu)) := by
-- proof
  set Λ := restrictPositiveCLFToCc u hu
  set μ := RealRMK.rieszMeasure Λ
  have := RealRMK.regular_rieszMeasure Λ
  constructor
  suffices hbnd : ∀ K : Set X, IsCompact K → μ K ≤ ENNReal.ofReal ‖u‖ by
    by_contra h
    push Not at h
    have htop : μ Set.univ = ⊤ := top_le_iff.mp h
    have hreg := (RealRMK.regular_rieszMeasure Λ).innerRegular
    have : ENNReal.ofReal ‖u‖ + 1 < μ Set.univ := by
      rw [htop]; exact le_top.lt_of_ne (by simp)
    obtain ⟨K, _, hKcompact, hKmeas⟩ := hreg isOpen_univ _ this
    have : μ K ≤ ENNReal.ofReal ‖u‖ := hbnd K hKcompact
    have : ENNReal.ofReal ‖u‖ + 1 ≤ μ K := le_of_lt hKmeas
    have : ENNReal.ofReal ‖u‖ + 1 ≤ ENNReal.ofReal ‖u‖ := le_trans ‹_› ‹_ ≤ ENNReal.ofReal ‖u‖›
    exact absurd this (not_le.mpr (ENNReal.lt_add_right (by simp) one_ne_zero))
  intro K hK
  obtain ⟨χ, hχ1, _, hχsupp, hχ01⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (Set.disjoint_empty K)
  let g : C_c(X, ℝ) := ⟨χ, hχsupp⟩
  have hΛg : Λ g ≤ ‖u‖ := by
    show u (inclusionCcC0 g) ≤ ‖u‖
    calc
      _ ≤ |u (inclusionCcC0 g)| := le_abs_self _
      _ = ‖u (inclusionCcC0 g)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖u‖ * ‖inclusionCcC0 g‖ := u.le_opNorm _
      _ ≤ ‖u‖ * 1 := by
        gcongr
        rw [show ‖inclusionCcC0 g‖ = ‖(inclusionCcC0 g).toBCF‖ by rfl]
        rw [BoundedContinuousFunction.norm_le (by positivity)]
        intro x
        simp only [Real.norm_eq_abs]
        rw [abs_le]
        have hgx : (inclusionCcC0 g).toBCF x = χ x := rfl
        constructor
        ·
          rw [hgx]
          linarith [(hχ01 x).1]
        ·
          rw [hgx]
          exact_mod_cast (hχ01 x).2
      _ = ‖u‖ := mul_one _
  calc
    _ ≤ ENNReal.ofReal (Λ g) :=
      RealRMK.rieszMeasure_le_of_eq_one Λ (fun x => (hχ01 x).1) hK (fun x hx => hχ1 hx)
    _ ≤ ENNReal.ofReal ‖u‖ := ENNReal.ofReal_le_ofReal hΛg

/--
[clf_eq_integral_of_agree_on_cc](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/RieszRepresentation.lean)
-/
@[path]
private lemma clf_eq_integral_of_agree_on_cc
  [MetricSpace X]
  [LocallyCompactSpace X]
  [MeasurableSpace X]
  [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]
  {v : ZeroAtInftyContinuousMap X ℝ →L[ℝ] ℝ}
  {f : C₀(X, ℝ)}
-- given
  (hcc : ∀ g : C_c(X, ℝ), v (g : C₀(X, ℝ)) = ∫ x, g x ∂μ) :
-- imply
  v f = ∫ x, f x ∂μ := by
-- proof
  by_contra hne
  have hne' : 0 < |v f - ∫ x, f x ∂μ| := abs_pos.mpr (sub_ne_zero.mpr hne)
  set C := ‖v‖ + (μ Set.univ).toReal + 1
  have hC : 0 < C := by positivity
  set δ := |v f - ∫ x, f x ∂μ| / (2 * C)
  have hδ : 0 < δ := by positivity
  obtain ⟨g, hg⟩ := main (f := f) (ε := δ) hδ
  have hcg : v (g : C₀(X, ℝ)) = ∫ x, (g : C₀(X, ℝ)) x ∂μ := hcc g
  have hv_bound : |v f - v (g : C₀(X, ℝ))| ≤ ‖v‖ * δ := by
    rw [show v f - v (g : C₀(X, ℝ)) = v (f - (g : C₀(X, ℝ))) by rw [map_sub]]
    calc
      _ = |v (f - (g : C₀(X, ℝ)))| := rfl
      _ = ‖v (f - (g : C₀(X, ℝ)))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖v‖ * ‖f - (g : C₀(X, ℝ))‖ := v.le_opNorm _
      _ ≤ ‖v‖ * δ := by gcongr
  have hfi : Integrable (fun x => f x) μ :=
    _root_.BoundedContinuousFunction.integrable μ f.toBCF
  have hgi : Integrable (fun x => (g : C₀(X, ℝ)) x) μ :=
    _root_.BoundedContinuousFunction.integrable μ (g : C₀(X, ℝ)).toBCF
  have hpoint : ∀ x, ‖f x - (g : C₀(X, ℝ)) x‖ ≤ δ := fun x =>
    calc
      _ = ‖f x - (g : C₀(X, ℝ)) x‖ := rfl
      _ = ‖(f - (g : C₀(X, ℝ))).toBCF x‖ := rfl
      _ ≤ ‖(f - (g : C₀(X, ℝ))).toBCF‖ := BoundedContinuousFunction.norm_coe_le_norm _ x
      _ = ‖f - (g : C₀(X, ℝ))‖ := rfl
      _ ≤ δ := hg
  have hμ_bound : |∫ x, f x ∂μ - ∫ x, (g : C₀(X, ℝ)) x ∂μ| ≤ (μ Set.univ).toReal * δ := by
    rw [show ∫ x, f x ∂μ - ∫ x, (g : C₀(X, ℝ)) x ∂μ =
      ∫ x, (f x - (g : C₀(X, ℝ)) x) ∂μ from (integral_sub hfi hgi).symm,
      show |∫ x, (f x - (g : C₀(X, ℝ)) x) ∂μ| =
        ‖∫ x, (f x - (g : C₀(X, ℝ)) x) ∂μ‖ from (Real.norm_eq_abs _).symm]
    calc
      _ = ‖∫ x, (f x - (g : C₀(X, ℝ)) x) ∂μ‖ := rfl
      _ ≤ ∫ x, ‖f x - (g : C₀(X, ℝ)) x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _, δ ∂μ := by
        apply integral_mono_of_nonneg
          (Eventually.of_forall fun x => norm_nonneg _)
          (integrable_const δ)
          (Eventually.of_forall hpoint)
      _ = (μ Set.univ).toReal * δ := by rw [integral_const, smul_eq_mul, Measure.real]
  have htri : |v f - ∫ x, f x ∂μ| ≤ (‖v‖ + (μ Set.univ).toReal) * δ := calc
    _ = |v f - ∫ x, f x ∂μ| := rfl
    _ = |v f - v (g : C₀(X, ℝ)) + (v (g : C₀(X, ℝ)) - ∫ x, f x ∂μ)| := by ring_nf
    _ ≤ |v f - v (g : C₀(X, ℝ))| + |v (g : C₀(X, ℝ)) - ∫ x, f x ∂μ| := abs_add_le _ _
    _ = |v f - v (g : C₀(X, ℝ))| + |∫ x, f x ∂μ - v (g : C₀(X, ℝ))| := by
      congr 1; exact abs_sub_comm _ _
    _ = |v f - v (g : C₀(X, ℝ))| + |∫ x, f x ∂μ - ∫ x, (g : C₀(X, ℝ)) x ∂μ| := by rw [hcg]
    _ ≤ ‖v‖ * δ + (μ Set.univ).toReal * δ := by linarith [hv_bound, hμ_bound]
    _ = (‖v‖ + (μ Set.univ).toReal) * δ := by ring
  have hcontra : |v f - ∫ x, f x ∂μ| < |v f - ∫ x, f x ∂μ| := calc
    _ ≤ (‖v‖ + (μ Set.univ).toReal) * δ := htri
    _ < C * δ := by gcongr; linarith
    _ = C * (|v f - ∫ x, f x ∂μ| / (2 * C)) := rfl
    _ = |v f - ∫ x, f x ∂μ| / 2 := by field_simp
    _ < |v f - ∫ x, f x ∂μ| := by linarith
  linarith

/--
[riesz_representation](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/RieszRepresentation.lean)
-/
@[path]
private lemma riesz_representation
  [MetricSpace X]
  [LocallyCompactSpace X]
  [MeasurableSpace X]
  [BorelSpace X]
  {u : ZeroAtInftyContinuousMap X ℝ →L[ℝ] ℝ} :
-- imply
  (∃ μ₁ μ₂ : Measure X, IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧ μ₁.Regular ∧ μ₂.Regular ∧ ∀ f : ZeroAtInftyContinuousMap X ℝ, u f = ∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂) ∧ (∀ μ₁ μ₂ ν₃ ν₄ : Measure X, IsFiniteMeasure μ₁ → IsFiniteMeasure μ₂ → IsFiniteMeasure ν₃ → IsFiniteMeasure ν₄ → μ₁.Regular → μ₂.Regular → ν₃.Regular → ν₄.Regular → (∀ f : ZeroAtInftyContinuousMap X ℝ, ∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂ = ∫ x, f x ∂ν₃ - ∫ x, f x ∂ν₄) → ∀ E : Set X, MeasurableSet E → μ₁.real E - μ₂.real E = ν₃.real E - ν₄.real E) := by
-- proof
  constructor
  ·
    obtain ⟨u_pos, u_neg, hu_pos_positive, hu_neg_positive, hu_decomp,
      _, _⟩ := dual_jordan_decomposition (u := u)
    set μ₁ := RealRMK.rieszMeasure (restrictPositiveCLFToCc u_pos hu_pos_positive)
    set μ₂ := RealRMK.rieszMeasure (restrictPositiveCLFToCc u_neg hu_neg_positive)
    have hμP_reg : μ₁.Regular := RealRMK.regular_rieszMeasure _
    have hμN_reg : μ₂.Regular := RealRMK.regular_rieszMeasure _
    have hμP_fin : IsFiniteMeasure μ₁ := rieszMeasure_finite_of_positive_CLF (u := u_pos) hu_pos_positive
    have hμN_fin : IsFiniteMeasure μ₂ := rieszMeasure_finite_of_positive_CLF (u := u_neg) hu_neg_positive
    refine ⟨μ₁, μ₂, hμP_fin, hμN_fin, hμP_reg, hμN_reg, ?_⟩
    intro f
    have hP : u_pos f = ∫ x, f x ∂μ₁ :=
      clf_eq_integral_of_agree_on_cc (v := u_pos) (μ := μ₁) (f := f)
        (fun g => (RealRMK.integral_rieszMeasure
          (restrictPositiveCLFToCc u_pos hu_pos_positive) g).symm)
    have hN : u_neg f = ∫ x, f x ∂μ₂ :=
      clf_eq_integral_of_agree_on_cc (v := u_neg) (μ := μ₂) (f := f)
        (fun g => (RealRMK.integral_rieszMeasure
          (restrictPositiveCLFToCc u_neg hu_neg_positive) g).symm)
    rw [hu_decomp]; simp only [ContinuousLinearMap.sub_apply]; linarith
  ·
    intro μ₁ μ₂ ν₃ ν₄ hμP hμN hνP hνN hμPr hμNr hνPr hνNr h E hE
    exact riesz_uniqueness (μ₁ := μ₁) (μ₂ := μ₂) (ν₃ := ν₃) (ν₄ := ν₄) (E := E) h
end


-- created on 2026-10-23
