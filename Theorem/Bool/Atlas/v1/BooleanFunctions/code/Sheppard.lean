module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.BooleanFunctions.code.Sheppard
public import Theorem.Bool.Atlas.v1.BooleanFunctions.code.Majority
public import Notation.Algebra.Power
public section
open MeasureTheory ProbabilityTheory Real GaussianStability


namespace GaussianStability

/--
[sheppard_formula_local](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/Sheppard.lean)
-/
theorem sheppard_formula_local
  {ρ : ℝ} (h : ρ > -1) (h' : ρ < 1) :
  gaussianNoiseStabilitySign ρ = 2 / π * Real.arcsin ρ := by
  sorry

end GaussianStability

namespace GaussianStability

/--
[sheppard_formula](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/Sheppard.lean)
-/
theorem sheppard_formula
  {ρ : ℝ}
-- given
  (h : ρ ∈ Set.Icc (-1 : ℝ) 1) :
-- imply
  gaussianNoiseStabilitySign ρ = 2 / π * Real.arcsin ρ := by
-- proof
  obtain ⟨hρ_lb, hρ_ub⟩ := h
  obtain h_neg1 | hρ_gt := eq_or_lt_of_le hρ_lb
  ·
    subst h_neg1
    simp only [Real.arcsin_neg_one]
    have hpi : π ≠ 0 := Real.pi_ne_zero
    rw [show (2 : ℝ) / π * -(π / 2) = -1 by field_simp]
    show gaussianNoiseStabilitySign (-1) = -1
    unfold gaussianNoiseStabilitySign
    have hmap_eq : (fun p : ℝ × ℝ => (p.1, (-1:ℝ) * p.1 + √(1 - (-1)²) * p.2)) =
      (fun p : ℝ × ℝ => (p.1, -p.1)) := by
      ext ⟨x, z⟩ <;> simp [Real.sqrt_zero]
    simp only [rhoCorrelatedGaussian, hmap_eq]
    have hmeas : Measurable (fun p : ℝ × ℝ => (p.1, -p.1)) := by fun_prop
    have hf_meas : AEStronglyMeasurable (fun p : ℝ × ℝ => signFn p.1 * signFn p.2)
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ => (p.1, -p.1))) := by
      have h1 : Measurable (fun p : ℝ × ℝ => signFn p.1) :=
        (Measurable.ite measurableSet_Ici measurable_const measurable_const).comp measurable_fst
      have h2 : Measurable (fun p : ℝ × ℝ => signFn p.2) :=
        (Measurable.ite measurableSet_Ici measurable_const measurable_const).comp measurable_snd
      exact h1.aestronglyMeasurable.mul h2.aestronglyMeasurable
    rw [integral_map hmeas.aemeasurable hf_meas]
    have h_ae : (fun p : ℝ × ℝ => signFn ((fun q : ℝ × ℝ => (q.1, -q.1)) p).1 * signFn ((fun q : ℝ × ℝ => (q.1, -q.1)) p).2) =ᵐ[(gaussianReal 0 1).prod (gaussianReal 0 1)] fun _ => (-1 : ℝ) := by
      rw [Filter.EventuallyEq, ae_iff]
      have hns : NullSingletonClass (gaussianReal (0:ℝ) 1) := nullSingletonClass_gaussianReal one_ne_zero
      have hnull : ((gaussianReal 0 1).prod (gaussianReal 0 1)) ({0} ×ˢ (Set.univ : Set ℝ)) = 0 := by
        rw [Measure.prod_prod,
          measure_singleton (μ := gaussianReal (0 : ℝ) 1) (self := hns) (x := 0), measure_univ, mul_one]
      refine measure_mono_null ?_ hnull
      intro ⟨x, z⟩ hxz
      change signFn x * signFn (-x) ≠ -1 at hxz
      simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
      by_contra hne
      apply hxz
      obtain hlt | hge := lt_or_ge x 0
      ·
        have hneg : ¬ (x ≥ 0) := not_le.mpr hlt
        have hx1 : signFn x = -1 := by simp [signFn, hneg]
        have hx2 : signFn (-x) = 1 := by
          have hpos : -x ≥ 0 := by linarith
          simp [signFn, hpos]
        rw [hx1, hx2]
        norm_num
      ·
        have hpos : x > 0 := lt_of_le_of_ne hge (Ne.symm hne)
        have hx1 : signFn x = 1 := by simp [signFn, hge]
        have hx2 : signFn (-x) = -1 := by
          have hneg : ¬ (-x ≥ 0) := by linarith
          simp [signFn, hneg]
        rw [hx1, hx2]
        norm_num
    rw [integral_congr_ae h_ae, integral_const]; simp
  ·
    obtain h_pos1 | hρ_lt := eq_or_lt_of_le hρ_ub
    ·
      subst h_pos1
      simp only [Real.arcsin_one]
      have hpi : π ≠ 0 := Real.pi_ne_zero
      rw [show (2 : ℝ) / π * (π / 2) = 1 by field_simp]
      show gaussianNoiseStabilitySign 1 = 1
      unfold gaussianNoiseStabilitySign
      have hmap_eq : (fun p : ℝ × ℝ => (p.1, (1:ℝ) * p.1 + √(1 - 1²) * p.2)) =
        (fun p : ℝ × ℝ => (p.1, p.1)) := by
        ext ⟨x, z⟩ <;> simp [Real.sqrt_zero]
      simp only [rhoCorrelatedGaussian, hmap_eq]
      have hmeas : Measurable (fun p : ℝ × ℝ => (p.1, p.1)) := by fun_prop
      have hf_meas : AEStronglyMeasurable (fun p : ℝ × ℝ => signFn p.1 * signFn p.2)
        (((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ => (p.1, p.1))) := by
        have h1 : Measurable (fun p : ℝ × ℝ => signFn p.1) :=
          (Measurable.ite measurableSet_Ici measurable_const measurable_const).comp measurable_fst
        have h2 : Measurable (fun p : ℝ × ℝ => signFn p.2) :=
          (Measurable.ite measurableSet_Ici measurable_const measurable_const).comp measurable_snd
        exact h1.aestronglyMeasurable.mul h2.aestronglyMeasurable
      rw [integral_map hmeas.aemeasurable hf_meas]
      have h_eq : (fun p : ℝ × ℝ => signFn ((fun q : ℝ × ℝ => (q.1, q.1)) p).1 * signFn ((fun q : ℝ × ℝ => (q.1, q.1)) p).2) = fun _ => (1 : ℝ) := by
        ext ⟨x, _⟩; simp only [signFn]; split_ifs <;> ring
      rw [h_eq, integral_const]; simp
    ·
      exact sheppard_formula_local hρ_gt hρ_lt

end GaussianStability

namespace GaussianStability

/--
[sheppard_formula_arccos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/Sheppard.lean)
-/
theorem sheppard_formula_arccos
  {ρ : ℝ}
-- given
  (h : ρ > -1)
  (h' : ρ < 1) :
-- imply
  Filter.Tendsto (fun k => BooleanFourier.noiseStability ρ (BooleanFourier.majorityFn (2 * k + 1))) Filter.atTop (nhds (1 - 2 / π * Real.arccos ρ)) := by
-- proof
  have hstab := BooleanFourier.noiseStability_majority_tendsto ρ h h'
  suffices heq : (2 : ℝ) / π * Real.arcsin ρ = 1 - 2 / π * Real.arccos ρ by
    rwa [heq] at hstab
  rw [Real.arccos_eq_pi_div_two_sub_arcsin]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

end GaussianStability


-- created on 2026-10-23
-- updated on 2026-12-29
