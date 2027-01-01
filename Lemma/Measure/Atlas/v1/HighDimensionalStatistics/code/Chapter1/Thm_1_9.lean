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
private lemma main
  [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}
  {a b : ℝ}
-- given
  (h_m : Measurable X)
  (h_a : ∀ᵐ ω ∂μ, a ≤ X ω)
  (h_b : ∀ᵐ ω ∂μ, X ω ≤ b)
  (h_mean : ∫ ω, X ω ∂μ = 0) :
-- imply
  HasSubgaussianMGF X ((‖b - a‖₊ / 2) ^ 2) μ := by
-- proof
  exact hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero h_m.aemeasurable
    ((h_a.and h_b).mono fun ω ⟨ha, hb⟩ => ⟨ha, hb⟩) h_mean

/--
[hoeffding_sum_upper_tail](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter1/Thm_1_9.lean)
-/
@[path]
private lemma hoeffding_sum_upper_tail
  [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ}
  {X : Fin n → Ω → ℝ}
  {a b : Fin n → ℝ}
  {t : ℝ}
-- given
  (h_ab : ∀ i, a i < b i)
  (h_m : ∀ i, Measurable (X i))
  (h_int : ∀ i, Integrable (X i) μ)
  (h_a : ∀ i, ∀ᵐ ω ∂μ, a i ≤ X i ω)
  (h_b : ∀ i, ∀ᵐ ω ∂μ, X i ω ≤ b i)
  (h_mean : ∀ i, ∫ ω, X i ω ∂μ = 0)
  (h_indep : iIndepFun (β := fun _ : Fin n => ℝ) X μ)
  (h_t : t > 0) :
-- imply
  μ {ω | ∑ i, X i ω > t} ≤
    ENNReal.ofReal (exp (-(2 * t ^ 2 / ∑ i, (b i - a i) ^ 2))) := by
-- proof
  have hSubG : ∀ i, HasSubgaussianMGF (X i) ((‖b i - a i‖₊ / 2) ^ 2) μ :=
    fun i => main (h_m i) (h_a i) (h_b i) (h_mean i)
  have hMGF : ∀ i s, ∫ ω, exp (s * X i ω) ∂μ ≤
      exp (s ^ 2 * (b i - a i) ^ 2 / 8) := by
    intro i s
    have hle := (hSubG i).mgf_le s
    unfold mgf at hle; simp only at hle
    calc ∫ ω, exp (s * X i ω) ∂μ
      ≤ exp (↑((‖b i - a i‖₊ / 2) ^ 2 : NNReal) * s ^ 2 / 2) := hle
      _ = exp (s ^ 2 * (b i - a i) ^ 2 / 8) := by
        congr 1; push_cast
        rw [Real.norm_of_nonneg (sub_nonneg.mpr (h_ab i).le)]; ring
  have hExpInt : ∀ i s, Integrable (fun ω => exp (s * X i ω)) μ :=
    fun i s => (hSubG i).integrable_exp_mul s
  set D := ∑ i, (b i - a i) ^ 2 with hD_def
  by_cases hn : n = 0
  · subst hn; simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have : {ω : Ω | t < 0} = ∅ := by ext ω; simp; linarith
    rw [this]; simp
  have hn_pos : n > 0 := Nat.pos_of_ne_zero hn
  have hD_pos : D > 0 :=
    Finset.sum_pos (fun i _ => sq_pos_of_pos (sub_pos.mpr (h_ab i)))
      ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
  set s_opt := 4 * t / D with hs_opt_def
  have hs_pos : s_opt > 0 := div_pos (by linarith [h_t]) hD_pos
  have h_subset : {ω : Ω | ∑ i, X i ω > t} ⊆ {ω | t ≤ ∑ i, X i ω} := by
    intro ω hω; simp only [mem_ofPred_eq] at hω ⊢; linarith
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) (le_of_lt (exp_pos _))]
  have h_toReal_le : (μ {ω | ∑ i, X i ω > t}).toReal ≤ μ.real {ω | t ≤ ∑ i, X i ω} := by
    rw [Measure.real_def]
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono h_subset)
  have h_sum_int : Integrable (fun ω => exp (s_opt * ∑ i, X i ω)) μ := by
    have h_eq : (fun ω => exp (s_opt * ∑ i, X i ω)) =
      (fun ω => exp (s_opt * (∑ i, X i) ω)) := by
      ext ω; simp [Finset.sum_apply]
    rw [h_eq]
    exact h_indep.integrable_exp_mul_sum h_m (fun i _ => hExpInt i s_opt)
  have h_chernoff := measure_ge_le_exp_mul_mgf (μ := μ) (X := fun ω => ∑ i, X i ω)
    t (le_of_lt hs_pos) h_sum_int
  have h_mgf_eq : mgf (fun ω => ∑ i, X i ω) μ s_opt =
    ∏ i, ∫ ω, exp (s_opt * X i ω) ∂μ := by
    unfold mgf; simp only
    have h_eq : (fun ω : Ω => exp (s_opt * ∑ i, X i ω)) =
      (fun ω => ∏ i, exp (s_opt * X i ω)) := by
      ext ω; rw [mul_sum, exp_sum]
    rw [h_eq]
    have key := h_indep.integral_fun_prod_comp
      (f := fun i x => exp (s_opt * x))
      (fun i => (h_m i).aemeasurable)
      (fun i => Continuous.aestronglyMeasurable
        (continuous_exp.comp (continuous_const.mul continuous_id)))
    convert key using 1
  have h_prod_bound : ∏ i, ∫ ω, exp (s_opt * X i ω) ∂μ ≤
    ∏ i, exp (s_opt ^ 2 * (b i - a i) ^ 2 / 8) := by
    apply Finset.prod_le_prod₀
    · intro i _; exact integral_nonneg (fun ω => le_of_lt (exp_pos _))
    · intro i _; exact hMGF i s_opt
  have h_prod_exp : ∏ i, exp (s_opt ^ 2 * (b i - a i) ^ 2 / 8) =
    exp (s_opt ^ 2 / 8 * D) := by
    rw [← exp_sum]; congr 1
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  calc (μ {ω | ∑ i, X i ω > t}).toReal
    ≤ μ.real {ω | t ≤ ∑ i, X i ω} := h_toReal_le
    _ ≤ exp (-s_opt * t) * mgf (fun ω => ∑ i, X i ω) μ s_opt := h_chernoff
    _ = exp (-s_opt * t) * ∏ i, ∫ ω, exp (s_opt * X i ω) ∂μ := by rw [h_mgf_eq]
    _ ≤ exp (-s_opt * t) * ∏ i, exp (s_opt ^ 2 * (b i - a i) ^ 2 / 8) :=
      mul_le_mul_of_nonneg_left h_prod_bound (le_of_lt (exp_pos _))
    _ = exp (-s_opt * t) * exp (s_opt ^ 2 / 8 * D) := by rw [h_prod_exp]
    _ = exp (-s_opt * t + s_opt ^ 2 / 8 * D) := by rw [← exp_add]
    _ = exp (-(2 * t ^ 2 / D)) := by
      congr 1; rw [hs_opt_def]; field_simp; ring

/--
[hoeffding_sum_lower_tail](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter1/Thm_1_9.lean)
-/
@[path]
private lemma hoeffding_sum_lower_tail
  [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ}
  {X : Fin n → Ω → ℝ}
  {a b : Fin n → ℝ}
  {t : ℝ}
-- given
  (h_ab : ∀ i, a i < b i)
  (h_m : ∀ i, Measurable (X i))
  (h_int : ∀ i, Integrable (X i) μ)
  (h_a : ∀ i, ∀ᵐ ω ∂μ, a i ≤ X i ω)
  (h_b : ∀ i, ∀ᵐ ω ∂μ, X i ω ≤ b i)
  (h_mean : ∀ i, ∫ ω, X i ω ∂μ = 0)
  (h_indep : iIndepFun (β := fun _ : Fin n => ℝ) X μ)
  (h_t : t > 0) :
-- imply
  μ {ω | ∑ i, X i ω < -t} ≤
    ENNReal.ofReal (exp (-(2 * t ^ 2 / ∑ i, (b i - a i) ^ 2))) := by
-- proof
  have hSubG : ∀ i, HasSubgaussianMGF (X i) ((‖b i - a i‖₊ / 2) ^ 2) μ :=
    fun i => main (h_m i) (h_a i) (h_b i) (h_mean i)
  have hMGF : ∀ i s, ∫ ω, exp (s * X i ω) ∂μ ≤
      exp (s ^ 2 * (b i - a i) ^ 2 / 8) := by
    intro i s
    have hle := (hSubG i).mgf_le s
    unfold mgf at hle; simp only at hle
    calc ∫ ω, exp (s * X i ω) ∂μ
      ≤ exp (↑((‖b i - a i‖₊ / 2) ^ 2 : NNReal) * s ^ 2 / 2) := hle
      _ = exp (s ^ 2 * (b i - a i) ^ 2 / 8) := by
        congr 1; push_cast
        rw [Real.norm_of_nonneg (sub_nonneg.mpr (h_ab i).le)]; ring
  have hExpInt : ∀ i s, Integrable (fun ω => exp (s * X i ω)) μ :=
    fun i s => (hSubG i).integrable_exp_mul s
  set D := ∑ i, (b i - a i) ^ 2 with hD_def
  by_cases hn : n = 0
  · subst hn; simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have : {ω : Ω | -t > 0} = ∅ := by ext ω; simp; linarith
    rw [this]; simp
  have hn_pos : n > 0 := Nat.pos_of_ne_zero hn
  have hD_pos : D > 0 :=
    Finset.sum_pos (fun i _ => sq_pos_of_pos (sub_pos.mpr (h_ab i)))
      ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
  set s_opt := -(4 * t / D) with hs_opt_def
  have hs_neg : s_opt ≤ 0 := by
    rw [hs_opt_def]; linarith [div_pos (by linarith : 4 * t > 0) hD_pos]
  have h_subset : {ω : Ω | ∑ i, X i ω < -t} ⊆ {ω | ∑ i, X i ω ≤ -t} := by
    intro ω hω; simp only [mem_ofPred_eq] at hω ⊢; linarith
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) (le_of_lt (exp_pos _))]
  have h_toReal_le : (μ {ω | ∑ i, X i ω < -t}).toReal ≤ μ.real {ω | ∑ i, X i ω ≤ -t} := by
    rw [Measure.real_def]
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono h_subset)
  have h_sum_int : Integrable (fun ω => exp (s_opt * ∑ i, X i ω)) μ := by
    have h_eq : (fun ω => exp (s_opt * ∑ i, X i ω)) =
      (fun ω => exp (s_opt * (∑ i, X i) ω)) := by
      ext ω; simp [Finset.sum_apply]
    rw [h_eq]
    exact h_indep.integrable_exp_mul_sum h_m (fun i _ => hExpInt i s_opt)
  have h_chernoff := measure_le_le_exp_mul_mgf (μ := μ) (X := fun ω => ∑ i, X i ω)
    (-t) hs_neg h_sum_int
  have h_mgf_eq : mgf (fun ω => ∑ i, X i ω) μ s_opt =
    ∏ i, ∫ ω, exp (s_opt * X i ω) ∂μ := by
    unfold mgf; simp only
    have h_eq : (fun ω : Ω => exp (s_opt * ∑ i, X i ω)) =
      (fun ω => ∏ i, exp (s_opt * X i ω)) := by
      ext ω; rw [mul_sum, exp_sum]
    rw [h_eq]
    have key := h_indep.integral_fun_prod_comp
      (f := fun i x => exp (s_opt * x))
      (fun i => (h_m i).aemeasurable)
      (fun i => Continuous.aestronglyMeasurable
        (continuous_exp.comp (continuous_const.mul continuous_id)))
    convert key using 1
  have h_prod_bound : ∏ i, ∫ ω, exp (s_opt * X i ω) ∂μ ≤
    ∏ i, exp (s_opt ^ 2 * (b i - a i) ^ 2 / 8) := by
    apply Finset.prod_le_prod₀
    · intro i _; exact integral_nonneg (fun ω => le_of_lt (exp_pos _))
    · intro i _; exact hMGF i s_opt
  have h_prod_exp : ∏ i, exp (s_opt ^ 2 * (b i - a i) ^ 2 / 8) =
    exp (s_opt ^ 2 / 8 * D) := by
    rw [← exp_sum]; congr 1
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  calc (μ {ω | ∑ i, X i ω < -t}).toReal
    ≤ μ.real {ω | ∑ i, X i ω ≤ -t} := h_toReal_le
    _ ≤ exp (-s_opt * -t) * mgf (fun ω => ∑ i, X i ω) μ s_opt := h_chernoff
    _ = exp (-s_opt * -t) * ∏ i, ∫ ω, exp (s_opt * X i ω) ∂μ := by rw [h_mgf_eq]
    _ ≤ exp (-s_opt * -t) * ∏ i, exp (s_opt ^ 2 * (b i - a i) ^ 2 / 8) :=
      mul_le_mul_of_nonneg_left h_prod_bound (le_of_lt (exp_pos _))
    _ = exp (-s_opt * -t) * exp (s_opt ^ 2 / 8 * D) := by rw [h_prod_exp]
    _ = exp (-s_opt * -t + s_opt ^ 2 / 8 * D) := by rw [← exp_add]
    _ = exp (-(2 * t ^ 2 / D)) := by
      congr 1; rw [hs_opt_def]; field_simp; ring

/--
[hoeffding_sample_mean_upper_tail](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter1/Thm_1_9.lean)
-/
@[path]
private lemma hoeffding_sample_mean_upper_tail
  [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ}
  {X : Fin n → Ω → ℝ}
  {a b : Fin n → ℝ}
  {t : ℝ}
-- given
  (h_n : n > 0)
  (h_ab : ∀ i, a i < b i)
  (h_m : ∀ i, Measurable (X i))
  (h_int : ∀ i, Integrable (X i) μ)
  (h_a : ∀ i, ∀ᵐ ω ∂μ, a i ≤ X i ω)
  (h_b : ∀ i, ∀ᵐ ω ∂μ, X i ω ≤ b i)
  (h_indep : iIndepFun (β := fun _ : Fin n => ℝ) X μ)
  (h_t : t > 0) :
-- imply
  μ {ω | (∑ i, X i ω) / ↑n - (∑ i, ∫ ω', X i ω' ∂μ) / ↑n > t} ≤
    ENNReal.ofReal (exp (-(2 * ↑n ^ 2 * t ^ 2 /
      ∑ i, (b i - a i) ^ 2))) := by
-- proof
  set Y : Fin n → Ω → ℝ := fun i ω => X i ω - ∫ ω', X i ω' ∂μ with hY_def
  have hn_pos : (↑n : ℝ) > 0 := Nat.cast_pos.mpr h_n
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have h_set_eq : {ω : Ω | (∑ i, X i ω) / ↑n - (∑ i, ∫ ω', X i ω' ∂μ) / ↑n > t}
    = {ω | ∑ i, Y i ω > ↑n * t} := by
    ext ω; simp only [mem_ofPred_eq, hY_def, Finset.sum_sub_distrib]
    constructor <;> intro h
    · rw [show (∑ i, X i ω) / ↑n - (∑ i, ∫ ω', X i ω' ∂μ) / ↑n =
      (∑ i, X i ω - ∑ i, ∫ ω', X i ω' ∂μ) / ↑n by field_simp] at h
      rwa [gt_iff_lt, lt_div_iff₀ hn_pos, mul_comm] at h
    · rw [show (∑ i, X i ω) / ↑n - (∑ i, ∫ ω', X i ω' ∂μ) / ↑n =
      (∑ i, X i ω - ∑ i, ∫ ω', X i ω' ∂μ) / ↑n by field_simp,
      gt_iff_lt, lt_div_iff₀ hn_pos, mul_comm]; exact h
  rw [h_set_eq]
  rw [show (-(2 * ↑n ^ 2 * t ^ 2 / ∑ i, (b i - a i) ^ 2) : ℝ)
    = -(2 * (↑n * t) ^ 2 / ∑ i, (b i - a i) ^ 2) by ring]
  have hY_indep : iIndepFun (β := fun _ : Fin n => ℝ) Y μ := by
    rw [hY_def]
    exact h_indep.comp (fun i => fun x => x - ∫ ω', X i ω' ∂μ)
      (fun i => measurable_sub_const _)
  have hYm : ∀ i, Measurable (Y i) := fun i => (h_m i).sub measurable_const
  have hYi : ∀ i, Integrable (Y i) μ := fun i => (h_int i).sub (integrable_const _)
  have hYa : ∀ i, ∀ᵐ ω ∂μ, (a i - ∫ ω', X i ω' ∂μ) ≤ Y i ω := by
    intro i; filter_upwards [h_a i] with ω hω; simp [hY_def]; linarith
  have hYb : ∀ i, ∀ᵐ ω ∂μ, Y i ω ≤ (b i - ∫ ω', X i ω' ∂μ) := by
    intro i; filter_upwards [h_b i] with ω hω; simp [hY_def]; linarith
  have hYmean : ∀ i, ∫ ω, Y i ω ∂μ = 0 := by
    intro i; simp [hY_def]
    rw [integral_sub (h_int i) (integrable_const _)]; simp [integral_const]
  have hab' : ∀ i, (a i - ∫ ω', X i ω' ∂μ) < (b i - ∫ ω', X i ω' ∂μ) :=
    fun i => sub_lt_sub_right (h_ab i) _
  have h_range_eq : (∑ i, ((b i - ∫ ω', X i ω' ∂μ) - (a i - ∫ ω', X i ω' ∂μ)) ^ 2)
    = ∑ i, (b i - a i) ^ 2 := by
    apply Finset.sum_congr rfl; intro i _; ring_nf
  rw [← h_range_eq]
  exact hoeffding_sum_upper_tail hab' hYm hYi hYa hYb hYmean hY_indep
    (t := ↑n * t) (mul_pos hn_pos h_t)

/--
[hoeffding_sample_mean_lower_tail](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter1/Thm_1_9.lean)
-/
@[path]
private lemma hoeffding_sample_mean_lower_tail
  [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ}
  {X : Fin n → Ω → ℝ}
  {a b : Fin n → ℝ}
  {t : ℝ}
-- given
  (h_n : n > 0)
  (h_ab : ∀ i, a i < b i)
  (h_m : ∀ i, Measurable (X i))
  (h_int : ∀ i, Integrable (X i) μ)
  (h_a : ∀ i, ∀ᵐ ω ∂μ, a i ≤ X i ω)
  (h_b : ∀ i, ∀ᵐ ω ∂μ, X i ω ≤ b i)
  (h_indep : iIndepFun (β := fun _ : Fin n => ℝ) X μ)
  (h_t : t > 0) :
-- imply
  μ {ω | (∑ i, X i ω) / ↑n - (∑ i, ∫ ω', X i ω' ∂μ) / ↑n < -t} ≤
    ENNReal.ofReal (exp (-(2 * ↑n ^ 2 * t ^ 2 /
      ∑ i, (b i - a i) ^ 2))) := by
-- proof
  set Y : Fin n → Ω → ℝ := fun i ω => X i ω - ∫ ω', X i ω' ∂μ with hY_def
  have hn_pos : (↑n : ℝ) > 0 := Nat.cast_pos.mpr h_n
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have h_set_eq : {ω : Ω | (∑ i, X i ω) / ↑n - (∑ i, ∫ ω', X i ω' ∂μ) / ↑n < -t}
    = {ω | ∑ i, Y i ω < -(↑n * t)} := by
    ext ω; simp only [mem_ofPred_eq, hY_def, Finset.sum_sub_distrib]
    constructor <;> intro h
    · rw [show (∑ i, X i ω) / ↑n - (∑ i, ∫ ω', X i ω' ∂μ) / ↑n =
      (∑ i, X i ω - ∑ i, ∫ ω', X i ω' ∂μ) / ↑n by field_simp] at h
      rw [div_lt_iff₀ hn_pos] at h; linarith
    · rw [show (∑ i, X i ω) / ↑n - (∑ i, ∫ ω', X i ω' ∂μ) / ↑n =
      (∑ i, X i ω - ∑ i, ∫ ω', X i ω' ∂μ) / ↑n by field_simp,
      div_lt_iff₀ hn_pos]; linarith
  rw [h_set_eq]
  rw [show (-(2 * ↑n ^ 2 * t ^ 2 / ∑ i, (b i - a i) ^ 2) : ℝ)
    = -(2 * (↑n * t) ^ 2 / ∑ i, (b i - a i) ^ 2) by ring]
  have hY_indep : iIndepFun (β := fun _ : Fin n => ℝ) Y μ := by
    rw [hY_def]
    exact h_indep.comp (fun i => fun x => x - ∫ ω', X i ω' ∂μ)
      (fun i => measurable_sub_const _)
  have hYm : ∀ i, Measurable (Y i) := fun i => (h_m i).sub measurable_const
  have hYi : ∀ i, Integrable (Y i) μ := fun i => (h_int i).sub (integrable_const _)
  have hYa : ∀ i, ∀ᵐ ω ∂μ, (a i - ∫ ω', X i ω' ∂μ) ≤ Y i ω := by
    intro i; filter_upwards [h_a i] with ω hω; simp [hY_def]; linarith
  have hYb : ∀ i, ∀ᵐ ω ∂μ, Y i ω ≤ (b i - ∫ ω', X i ω' ∂μ) := by
    intro i; filter_upwards [h_b i] with ω hω; simp [hY_def]; linarith
  have hYmean : ∀ i, ∫ ω, Y i ω ∂μ = 0 := by
    intro i; simp [hY_def]
    rw [integral_sub (h_int i) (integrable_const _)]; simp [integral_const]
  have hab' : ∀ i, (a i - ∫ ω', X i ω' ∂μ) < (b i - ∫ ω', X i ω' ∂μ) :=
    fun i => sub_lt_sub_right (h_ab i) _
  have h_range_eq : (∑ i, ((b i - ∫ ω', X i ω' ∂μ) - (a i - ∫ ω', X i ω' ∂μ)) ^ 2)
    = ∑ i, (b i - a i) ^ 2 := by
    apply Finset.sum_congr rfl; intro i _; ring_nf
  rw [← h_range_eq]
  exact hoeffding_sum_lower_tail hab' hYm hYi hYa hYb hYmean hY_indep
    (t := ↑n * t) (mul_pos hn_pos h_t)

/--
[theorem_1_9_sample_mean](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter1/Thm_1_9.lean)
-/
@[path]
private lemma theorem_1_9_sample_mean
  [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ}
  {X : Fin n → Ω → ℝ}
  {a b : Fin n → ℝ}
  {t : ℝ}
-- given
  (h_n : n > 0)
  (h_ab : ∀ i, a i < b i)
  (h_m : ∀ i, Measurable (X i))
  (h_int : ∀ i, Integrable (X i) μ)
  (h_a : ∀ i, ∀ᵐ ω ∂μ, a i ≤ X i ω)
  (h_b : ∀ i, ∀ᵐ ω ∂μ, X i ω ≤ b i)
  (h_indep : iIndepFun (β := fun _ : Fin n => ℝ) X μ)
  (h_t : t > 0) :
-- imply
  μ {ω | (∑ i, X i ω) / ↑n - (∑ i, ∫ ω', X i ω' ∂μ) / ↑n > t} ≤ ENNReal.ofReal (exp (-(2 * ↑n ^ 2 * t ^ 2 / ∑ i, (b i - a i) ^ 2))) ∧ μ {ω | (∑ i, X i ω) / ↑n - (∑ i, ∫ ω', X i ω' ∂μ) / ↑n < -t} ≤ ENNReal.ofReal (exp (-(2 * ↑n ^ 2 * t ^ 2 / ∑ i, (b i - a i) ^ 2))) :=
-- proof
  ⟨hoeffding_sample_mean_upper_tail h_n h_ab h_m h_int h_a h_b h_indep (t := t) h_t,
    hoeffding_sample_mean_lower_tail h_n h_ab h_m h_int h_a h_b h_indep (t := t) h_t⟩


-- created on 2026-10-23
-- updated on 2027-01-01
-- Accepted style lint (path-preserving): `fin-getelem-app` is a false positive
-- (`∀ i, X i` leaves `i`'s type open, so `X[i]` cannot infer `i : Fin n`), and
-- `prefer-unicode-pow` stays at `^ 2` because the `²` postfix is not in scope here.
