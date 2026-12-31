import Mathlib
import Initialize.Tactic.Attr.Basic
import Def.Probability.WaldSecondEquation
open MeasureTheory ProbabilityTheory Finset ENNReal Filter


/--
[wald_diagonal_terms](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/WaldSecondEquation.lean)
-/
@[path]
private lemma wald_diagonal_terms
  {m : MeasurableSpace Ω}
  {μ : Measure Ω}
  [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ}
  {f : Filtration ℕ m}
  {T : Ω → ℕ}
-- given
  (hX_iid : ∀ i j, IdentDistrib (X i) (X j) μ μ)
  (hX_ind : iIndepFun (β := fun _ => ℝ) X μ)
  (_hX_int : Integrable (X 0) μ)
  (hX_sq_int : Integrable (fun ω => (X 0 ω) ^ 2) μ)
  (hT : IsStoppingTime f (fun ω => (T ω : WithTop ℕ)))
  (hXf : ∀ k, Indep (MeasurableSpace.comap (X k) inferInstance) (f k) μ)
  (hT_int : Integrable (fun ω => (T ω : ℝ)) μ) :
-- imply
  ∫ ω, (∑ i ∈ Finset.range (T ω), (X i ω) ^ 2) ∂μ = (∫ ω, (X 0 ω) ^ 2 ∂μ) * (∫ ω, (T ω : ℝ) ∂μ) := by
-- proof
  sorry
private lemma cross_pair_integral_zero
  {m : MeasurableSpace Ω}
  {μ : Measure Ω}
  [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ}
  {f : Filtration ℕ m}
  {T : Ω → ℕ}
-- given
  (hX_iid : ∀ i j, IdentDistrib (X i) (X j) μ μ)
  (hX_int : Integrable (X 0) μ)
  (hmean : ∫ ω, X 0 ω ∂μ = 0)
  (hT : IsStoppingTime f (fun ω => (T ω : WithTop ℕ)))
  (hXf : ∀ k, Indep (MeasurableSpace.comap (X k) inferInstance) (f k) μ)
  (hadapt : ∀ j k, j < k → @Measurable Ω ℝ (f k) inferInstance (X j))
  (j i : ℕ)
  (hji : j < i) :
-- imply
  ∫ ω, (if i < T ω then X j ω * X i ω else 0) ∂μ = 0 := by
-- proof
  have h_eq : (fun ω => if i < T ω then X j ω * X i ω else 0) =
    fun ω => (X j ω * Set.indicator {ω | i < T ω} (fun _ => (1 : ℝ)) ω) * X i ω := by
    ext ω; simp only [Set.indicator, Set.mem_ofPred_eq]; split_ifs <;> ring
  rw [h_eq]
  set g : Ω → ℝ := fun ω => X j ω * Set.indicator {ω | i < T ω} (fun _ => (1 : ℝ)) ω
  have hind_meas : @MeasurableSet Ω (f i) {ω | i < T ω} := by
    have : {ω : Ω | i < T ω} = {ω : Ω | (i : WithTop ℕ) < (T ω : WithTop ℕ)} := by
      ext ω; simp
    rw [this]; exact hT.measurableSet_gt i
  have hg_meas : @Measurable Ω ℝ (f i) inferInstance g :=
    (hadapt j i hji).mul (@Measurable.indicator Ω ℝ {ω | i < T ω} (fun _ => (1 : ℝ))
      (f i) inferInstance _ (@measurable_const ℝ Ω inferInstance (f i) (a := 1)) hind_meas)
  have hindep : IndepFun (X i) g μ := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (hXf i)
      (MeasurableSpace.comap_le_iff_le_map.mpr hg_meas.le_map)
  have hmean_i : ∫ ω, X i ω ∂μ = 0 := by rw [(hX_iid i 0).integral_eq]; exact hmean
  rw [hindep.symm.integral_fun_mul_eq_mul_integral
    (hg_meas.mono (f.le i) le_rfl).aestronglyMeasurable
    ((hX_iid i 0).integrable_iff.mpr hX_int).aestronglyMeasurable, hmean_i, mul_zero]

/--
[wald_cross_terms_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/WaldSecondEquation.lean)
-/
@[path]
private lemma wald_cross_terms_zero
  {m : MeasurableSpace Ω}
  {μ : Measure Ω}
  [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ}
  {f : Filtration ℕ m}
  {T : Ω → ℕ}
-- given
  (hX_iid : ∀ i j, IdentDistrib (X i) (X j) μ μ)
  (hX_ind : iIndepFun (β := fun _ => ℝ) X μ)
  (hX_int : Integrable (X 0) μ)
  (hmean : ∫ ω, X 0 ω ∂μ = 0)
  (hT : IsStoppingTime f (fun ω => (T ω : WithTop ℕ)))
  (hXf : ∀ k, Indep (MeasurableSpace.comap (X k) inferInstance) (f k) μ)
  (hadapt : ∀ j k, j < k → @Measurable Ω ℝ (f k) inferInstance (X j))
  (haesm : ∀ n, AEStronglyMeasurable (fun ω => if n < T ω then ∑ j ∈ Finset.range n, X j ω * X n ω else 0) μ)
  (hsumm : ∑' n, ∫⁻ ω, ‖(if n < T ω then ∑ j ∈ Finset.range n, X j ω * X n ω else 0)‖ₑ ∂μ ≠ ⊤) :
-- imply
  ∫ ω, (∑ i ∈ Finset.range (T ω), ∑ j ∈ Finset.range i, X j ω * X i ω) ∂μ = 0 := by
-- proof
  sorry
private lemma sum_sq_expansion
-- given
  (n : ℕ)
  (f : ℕ → ℝ) :
-- imply
  (∑ i ∈ Finset.range n, f i) ^ 2 = ∑ i ∈ Finset.range n, (f i) ^ 2 + 2 * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, f j * f i := by
-- proof
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]; rw [add_sq', ih]
    have h1 : (2 * ∑ i ∈ Finset.range n, f i) * f n =
      2 * (∑ j ∈ Finset.range n, f j * f n) := by
      rw [mul_assoc]; congr 1; exact Finset.sum_mul (Finset.range n) f (f n)
    rw [h1]; linarith

/--
[integrable_stopped_sum_sq_diag](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/WaldSecondEquation.lean)
-/
@[path]
private lemma integrable_stopped_sum_sq_diag
  {m : MeasurableSpace Ω}
  {μ : Measure Ω}
  [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ}
  {f : Filtration ℕ m}
  {T : Ω → ℕ}
-- given
  (hX_iid : ∀ i j, IdentDistrib (X i) (X j) μ μ)
  (hX_ind : iIndepFun (β := fun _ => ℝ) X μ)
  (hX_sq_int : Integrable (fun ω => (X 0 ω) ^ 2) μ)
  (hT : IsStoppingTime f (fun ω => (T ω : WithTop ℕ)))
  (hXf : ∀ k, Indep (MeasurableSpace.comap (X k) inferInstance) (f k) μ)
  (hT_int : Integrable (fun ω => (T ω : ℝ)) μ) :
-- imply
  Integrable (fun ω => ∑ i ∈ Finset.range (T ω), (X i ω) ^ 2) μ := by
-- proof
  sorry


-- created on 2026-10-23
-- updated on 2026-11-05
