import Mathlib
import Initialize.Tactic.Attr.Basic
import Def.Probability.WaldSecondEquation
import Lemma.Measure.Atlas.v1.Probability.code.WaldEquation
open MeasureTheory ProbabilityTheory Finset ENNReal Filter Measure


/--
[wald_diagonal_terms](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/WaldSecondEquation.lean)
-/
@[path]
private lemma main
  [m₀ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ}
  {f : Filtration ℕ m₀}
  {T : Ω → ℕ}
-- given
  (h_iid : ∀ i j, IdentDistrib (X i) (X j) μ μ)
  (h_ind : iIndepFun (β := fun _ => ℝ) X μ)
  (h_sq_int : Integrable (fun ω => X 0 ω ^ 2) μ)
  (h_T : IsStoppingTime f (fun ω => (T ω : WithTop ℕ)))
  (h_f : ∀ k, Indep (MeasurableSpace.comap (X k) inferInstance) (f k) μ)
  (h_T_int : Integrable (fun ω => (T ω : ℝ)) μ) :
-- imply
  ∫ ω, (∑ i < T ω, X i ω ^ 2) ∂μ = (∫ ω, X 0 ω ^ 2 ∂μ) * ∫ ω, (T ω : ℝ) ∂μ := by
-- proof
  let Y : ℕ → Ω → ℝ := fun i ω => X i ω ^ 2
  show ∫ ω, (∑ i < T ω, Y i ω) ∂μ = (∫ ω, Y 0 ω ∂μ) * ∫ ω, (T ω : ℝ) ∂μ
  have sq_meas : Measurable (fun x : ℝ => x ^ 2) := measurable_id.pow_const 2
  have hY_iid : ∀ i j, IdentDistrib (Y i) (Y j) μ μ :=
    fun i j => (h_iid i j).comp sq_meas
  have hY_ind : iIndepFun (β := fun _ => ℝ) Y μ :=
    h_ind.comp (fun _ => fun x => x ^ 2) (fun _ => sq_meas)
  have hY_int : Integrable (Y 0) μ := h_sq_int
  have hYf : ∀ k, Indep (MeasurableSpace.comap (Y k) inferInstance) (f k) μ := by
    intro k
    exact indep_of_indep_of_le_left (h_f k)
      (fun s ⟨t, ht, hts⟩ => ⟨(fun x => x ^ 2) ⁻¹' t, sq_meas ht, hts⟩)
  have hT_meas : Measurable T := measurable_of_isStoppingTime h_T
  simp only [Nat.Iio_eq_range]
  simp_rw [sum_range_eq_tsum_ite (fun i => Y i _) (T _)]
  rw [integral_tsum (fun n => aesm_summand hY_iid hY_int hT_meas n)
    (summability_condition hY_ind hY_int hY_iid h_T hYf h_T_int)]
  simp_rw [indep_factor hY_int hY_iid h_T hYf]
  simp_rw [(hY_iid _ 0).integral_eq]
  rw [tsum_mul_left]
  congr 1
  exact (integral_nat_eq_tsum_prob hT_meas h_T_int).symm

/--
[cross_pair_integral_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/WaldSecondEquation.lean)
-/
private lemma cross_pair_integral_zero
  [m₀ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ}
  {f : Filtration ℕ m₀}
  {T : Ω → ℕ}
  {j i : ℕ}
-- given
  (h_iid : ∀ i j, IdentDistrib (X i) (X j) μ μ)
  (h_int : Integrable (X 0) μ)
  (h_mean : ∫ ω, X 0 ω ∂μ = 0)
  (h_T : IsStoppingTime f (fun ω => (T ω : WithTop ℕ)))
  (h_f : ∀ k, Indep (MeasurableSpace.comap (X k) inferInstance) (f k) μ)
  (h_adap : ∀ j k, j < k → @Measurable Ω ℝ (f k) inferInstance (X j))
  (h_ji : j < i) :
-- imply
  ∫ ω, (if i < T ω then X j ω * X i ω else 0) ∂μ = 0 := by
-- proof
  have h_eq : (fun ω => if i < T ω then X j ω * X i ω else 0) =
    fun ω => X j ω * Set.indicator {ω | i < T ω} (fun _ => (1 : ℝ)) ω * X i ω := by
    ext ω; simp only [Set.indicator, Set.mem_ofPred_eq]; split_ifs <;> ring
  rw [h_eq]
  set g : Ω → ℝ := fun ω => X j ω * Set.indicator {ω | i < T ω} (fun _ => (1 : ℝ)) ω
  have hind_meas : @MeasurableSet Ω (f i) {ω | i < T ω} := by
    have : {ω : Ω | i < T ω} = {ω : Ω | (i : WithTop ℕ) < (T ω : WithTop ℕ)} := by
      ext ω; simp
    rw [this]; exact h_T.measurableSet_gt i
  have hg_meas : @Measurable Ω ℝ (f i) inferInstance g :=
    (h_adap j i h_ji).mul (@Measurable.indicator Ω ℝ {ω | i < T ω} (fun _ => (1 : ℝ))
      (f i) inferInstance _ (@measurable_const ℝ Ω inferInstance (f i) (a := 1)) hind_meas)
  have hindep : IndepFun (X i) g μ := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (h_f i)
      (MeasurableSpace.comap_le_iff_le_map.mpr hg_meas.le_map)
  have hmean_i : ∫ ω, X i ω ∂μ = 0 := (h_iid i 0).integral_eq.trans h_mean
  rw [hindep.symm.integral_fun_mul_eq_mul_integral
    (hg_meas.mono (f.le i) le_rfl).aestronglyMeasurable
    ((h_iid i 0).integrable_iff.mpr h_int).aestronglyMeasurable, hmean_i, mul_zero]

/--
[wald_cross_terms_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/WaldSecondEquation.lean)
-/
@[path]
private lemma wald_cross_terms_zero
  [m₀ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ}
  {f : Filtration ℕ m₀}
  {T : Ω → ℕ}
-- given
  (h_iid : ∀ i j, IdentDistrib (X i) (X j) μ μ)
  (h_ind : iIndepFun (β := fun _ => ℝ) X μ)
  (h_int : Integrable (X 0) μ)
  (h_mean : ∫ ω, X 0 ω ∂μ = 0)
  (h_T : IsStoppingTime f (fun ω => (T ω : WithTop ℕ)))
  (h_f : ∀ k, Indep (MeasurableSpace.comap (X k) inferInstance) (f k) μ)
  (h_adap : ∀ j k, j < k → @Measurable Ω ℝ (f k) inferInstance (X j))
  (h_aesm : ∀ n, AEStronglyMeasurable (fun ω => if n < T ω then ∑ j < n, X j ω * X n ω else 0) μ)
  (h_summ : ∑' n, ∫⁻ ω, ‖(if n < T ω then ∑ j < n, X j ω * X n ω else 0)‖ₑ ∂μ ≠ ⊤) :
-- imply
  ∫ ω, (∑ i < T ω, ∑ j < i, X j ω * X i ω) ∂μ = 0 := by
-- proof
  have h_eq : (fun ω => ∑ i < T ω, ∑ j < i, X j ω * X i ω) =
    fun ω => ∑' i, if i < T ω then ∑ j < i, X j ω * X i ω else 0 := by
    ext ω; simp only [Nat.Iio_eq_range]; exact sum_range_eq_tsum_ite _ _
  rw [h_eq]
  rw [integral_tsum h_aesm h_summ]
  have each_zero : ∀ i, ∫ ω, (if i < T ω then ∑ j < i, X j ω * X i ω else 0) ∂μ = 0 := by
    intro i
    have h_dist : (fun ω => if i < T ω then ∑ j < i, X j ω * X i ω else 0) =
      fun ω => ∑ j < i, if i < T ω then X j ω * X i ω else 0 := by
      ext ω; split_ifs <;> simp
    rw [h_dist, integral_finsetSum]
    ·
      apply Finset.sum_eq_zero
      intro j hj
      exact cross_pair_integral_zero h_iid h_int h_mean h_T h_f h_adap (Finset.mem_Iio.mp hj)
    ·
      intro j hj
      have hji : j < i := Finset.mem_Iio.mp hj
      have hj_int : Integrable (X j) μ := (h_iid j 0).integrable_iff.mpr h_int
      have hi_int : Integrable (X i) μ := (h_iid i 0).integrable_iff.mpr h_int
      have hindep := h_ind.indepFun (Nat.ne_of_lt hji)
      have hprod : Integrable (fun ω => X j ω * X i ω) μ := by
        show Integrable (X j * X i) μ; exact hindep.integrable_mul hj_int hi_int
      have h_ite : (fun ω => if i < T ω then X j ω * X i ω else 0) =
        Set.indicator {ω | i < T ω} (fun ω => X j ω * X i ω) := by
        ext ω; simp [Set.indicator]
      rw [h_ite]
      exact hprod.indicator ((measurable_of_isStoppingTime h_T) (measurableSet_Ioi (a := i)))
  simp only [each_zero, tsum_zero]

/--
[integrable_stopped_sum_sq_diag](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/WaldSecondEquation.lean)
-/
@[path]
private lemma integrable_stopped_sum_sq_diag
  [m₀ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ}
  {f : Filtration ℕ m₀}
  {T : Ω → ℕ}
-- given
  (h_iid : ∀ i j, IdentDistrib (X i) (X j) μ μ)
  (h_ind : iIndepFun (β := fun _ => ℝ) X μ)
  (h_sq_int : Integrable (fun ω => X 0 ω ^ 2) μ)
  (h_T : IsStoppingTime f (fun ω => (T ω : WithTop ℕ)))
  (h_f : ∀ k, Indep (MeasurableSpace.comap (X k) inferInstance) (f k) μ)
  (h_T_int : Integrable (fun ω => (T ω : ℝ)) μ) :
-- imply
  Integrable (fun ω => ∑ i < T ω, X i ω ^ 2) μ := by
-- proof
  let Y : ℕ → Ω → ℝ := fun i ω => X i ω ^ 2
  have sq_meas : Measurable (fun x : ℝ => x ^ 2) := measurable_id.pow_const 2
  have hY_iid : ∀ i j, IdentDistrib (Y i) (Y j) μ μ :=
    fun i j => (h_iid i j).comp sq_meas
  have hY_ind : iIndepFun (β := fun _ => ℝ) Y μ :=
    h_ind.comp (fun _ => fun x => x ^ 2) (fun _ => sq_meas)
  have hY_int : Integrable (Y 0) μ := h_sq_int
  have hYf : ∀ k, Indep (MeasurableSpace.comap (Y k) inferInstance) (f k) μ := by
    intro k
    exact indep_of_indep_of_le_left (h_f k)
      (fun s ⟨t, ht, hts⟩ => ⟨(fun x => x ^ 2) ⁻¹' t, sq_meas ht, hts⟩)
  simp only [Nat.Iio_eq_range]
  simp_rw [sum_range_eq_tsum_ite (fun i => X i _ ^ 2) (T _)]
  have hg : ∀ i, AEStronglyMeasurable (fun ω => if i < T ω then Y i ω else 0) μ :=
    fun n => aesm_summand hY_iid hY_int (measurable_of_isStoppingTime h_T) n
  have hg' : ∑' i, ∫⁻ a, ‖(if i < T a then Y i a else 0)‖ₑ ∂μ ≠ ⊤ :=
    summability_condition hY_ind hY_int hY_iid h_T hYf h_T_int
  have hg'' : ∀ i, AEMeasurable (fun x => ‖(if i < T x then Y i x else 0)‖ₑ) μ :=
    fun i => (hg i).enorm
  have hlt : ∫⁻ a, ∑' i, ‖(if i < T a then Y i a else 0)‖ₑ ∂μ ≠ ⊤ := by
    rwa [lintegral_tsum hg'']
  have haesm : AEStronglyMeasurable (fun a => ∑' i, if i < T a then Y i a else 0) μ := by
    refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (f := fun N a => ∑ i < N, if i < T a then Y i a else 0) ?_ ?_
    ·
      intro N
      have hN : (fun a => ∑ i < N, if i < T a then Y i a else 0) =
        ∑ i < N, fun ω => if i < T ω then Y i ω else 0 := by
        ext a; simp [Finset.sum_apply]
      rw [hN]
      exact Finset.aestronglyMeasurable_sum _ (fun i _ => hg i)
    ·
      filter_upwards [ae_lt_top' (AEMeasurable.tsum hg'') hlt] with a ha
      have hs : Summable (fun n => if n < T a then Y n a else 0) := by
        have hn : Summable (fun n => ‖if n < T a then Y n a else 0‖) := by
          have hnorm : (fun n => ‖if n < T a then Y n a else 0‖) =
            fun n => (‖if n < T a then Y n a else 0‖₊ : ℝ) := by ext; simp
          rw [hnorm]
          exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp
            (by simp only [enorm_eq_nnnorm] at ha; exact ha.ne))
        exact hn.of_norm
      simpa only [Nat.Iio_eq_range] using hs.hasSum.tendsto_sum_nat
  have hfi : HasFiniteIntegral (fun a => ∑' i, if i < T a then Y i a else 0) μ := by
    rw [hasFiniteIntegral_iff_enorm]
    calc
      _ ≤ ∫⁻ a, ∑' i, ‖(if i < T a then Y i a else 0)‖ₑ ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_lt_top' (AEMeasurable.tsum hg'') hlt] with a ha
        simp only [enorm_eq_nnnorm]
        have hs : Summable (fun n => ‖if n < T a then Y n a else 0‖₊) := by
          exact ENNReal.tsum_coe_ne_top_iff_summable.mp
            (by simp only [enorm_eq_nnnorm] at ha; exact ha.ne)
        exact (ENNReal.coe_le_coe.mpr (nnnorm_tsum_le hs)).trans
          (ENNReal.coe_tsum hs ▸ le_refl _)
      _ = ∑' i, ∫⁻ a, ‖(if i < T a then Y i a else 0)‖ₑ ∂μ := lintegral_tsum hg''
      _ < ⊤ := lt_top_iff_ne_top.mpr hg'
  exact ⟨haesm, hfi⟩


-- created on 2026-10-23
-- updated on 2027-01-01
-- Accepted style lint (path-preserving): prefer-unicode-pow is left as `^ 2`
-- because the `²` postfix is not in scope in this checkout.
