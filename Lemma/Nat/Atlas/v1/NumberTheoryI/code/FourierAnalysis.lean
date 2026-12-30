module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.v1.Atlas.NumberTheoryI.code.FourierAnalysis
open MeasureTheory Complex Real FourierAnalysis
open scoped FourierTransform SchwartzMap
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[fourier_schwartz_equiv](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FourierAnalysis.lean)
-/
@[path]
private lemma main :
-- imply
  ∃ (Φ : SchwartzSpace ≃L[ℂ] SchwartzSpace), ∀ f : SchwartzSpace, (Φ f : ℝ → ℂ) = 𝓕 (f : ℝ → ℂ) :=
-- proof
  ⟨FourierTransform.fourierCLE ℂ SchwartzSpace, fun f => by
    simp [FourierTransform.fourierCLE]
    rfl⟩


/--
[fourier_schwartz_equiv](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FourierAnalysis.lean)
-/
public abbrev FourierAnalysis.fourier_schwartz_equiv := @_root_.main



/--
[real_inner_eq_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FourierAnalysis.lean)
-/
@[path]
private lemma real_inner_eq_mul_path
  {x y : ℝ} :
-- imply
  @inner ℝ ℝ _ x y = x * y := by
-- proof
  simp [inner, mul_comm]


/--
[real_inner_eq_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FourierAnalysis.lean)
-/
public abbrev FourierAnalysis.real_inner_eq_mul := @_root_.real_inner_eq_mul_path



/--
[fourier_transform_scaling](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FourierAnalysis.lean)
-/
@[path]
private lemma fourier_transform_scaling_path
  {f : ℝ → ℂ}
  {a : ℝ}
  {y : ℝ}
-- given
  (ha : 0 < a) :
-- imply
  𝓕 (fun x => f (a * x)) y = (a : ℂ)⁻¹ • 𝓕 f (y / a) := by
-- proof
  simp only [Real.fourier_eq, real_inner_eq_mul_path]
  have ha' : a ≠ 0 := ne_of_gt ha
  let g : ℝ → ℂ := fun v => (𝐞 (-(v * (y / a)))) • f v
  have hg : ∀ v, g (a * v) = (𝐞 (-(v * y))) • f (a * v) := by
    intro v; simp only [g]; congr 1; congr 1; field_simp
  simp_rw [← hg]
  rw [Measure.integral_comp_mul_left g a, abs_of_pos (inv_pos.mpr ha)]
  change (a⁻¹ : ℝ) • ∫ v, g v = ((↑a : ℂ)⁻¹) • ∫ v, (𝐞 (-(v * (y / a)))) • f v
  simp only [g, Complex.real_smul, Complex.ofReal_inv, smul_eq_mul]


/--
[fourier_transform_scaling](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FourierAnalysis.lean)
-/
public abbrev FourierAnalysis.fourier_transform_scaling := @_root_.fourier_transform_scaling_path



/--
[fderiv_fourier_eq_fourier_neg_smul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FourierAnalysis.lean)
-/
@[path]
private lemma fderiv_fourier_eq_fourier_neg_smul_path
  (f : SchwartzSpace) :
-- imply
  SchwartzMap.fderivCLM ℂ ℝ ℂ (𝓕 f) = 𝓕 (-(2 * ↑π * Complex.I) • SchwartzMap.smulRightCLM ℂ ℂ (innerSL ℝ) f) :=
-- proof
  SchwartzMap.fderivCLM_fourier_eq ℂ f


/--
[fderiv_fourier_eq_fourier_neg_smul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FourierAnalysis.lean)
-/
public abbrev FourierAnalysis.fderiv_fourier_eq_fourier_neg_smul := @_root_.fderiv_fourier_eq_fourier_neg_smul_path



/--
[fourier_fderiv_eq_smul_fourier](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FourierAnalysis.lean)
-/
@[path]
private lemma fourier_fderiv_eq_smul_fourier_path
  (f : SchwartzSpace) :
-- imply
  𝓕 (SchwartzMap.fderivCLM ℂ ℝ ℂ f) = (2 * ↑π * Complex.I) • SchwartzMap.smulRightCLM ℂ ℂ (innerSL ℝ) (𝓕 f) :=
-- proof
  SchwartzMap.fourier_fderivCLM_eq ℂ f


/--
[fourier_fderiv_eq_smul_fourier](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FourierAnalysis.lean)
-/
public abbrev FourierAnalysis.fourier_fderiv_eq_smul_fourier := @_root_.fourier_fderiv_eq_smul_fourier_path



/--
[fourier_fderiv_interchange](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FourierAnalysis.lean)
-/
@[path]
private lemma fourier_fderiv_interchange_path
  {f : SchwartzSpace} :
-- imply
  (SchwartzMap.fderivCLM ℂ ℝ ℂ (𝓕 f) = 𝓕 (-(2 * ↑π * Complex.I) • SchwartzMap.smulRightCLM ℂ ℂ (innerSL ℝ) f)) ∧ (𝓕 (SchwartzMap.fderivCLM ℂ ℝ ℂ f) = (2 * ↑π * Complex.I) • SchwartzMap.smulRightCLM ℂ ℂ (innerSL ℝ) (𝓕 f)) :=
-- proof
  ⟨fderiv_fourier_eq_fourier_neg_smul_path f, fourier_fderiv_eq_smul_fourier_path f⟩


/--
[fourier_fderiv_interchange](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FourierAnalysis.lean)
-/
public abbrev FourierAnalysis.fourier_fderiv_interchange := @_root_.fourier_fderiv_interchange_path



/--
[poisson_summation](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FourierAnalysis.lean)
-/
@[path]
private lemma poisson_summation_path
  {f : SchwartzSpace} :
-- imply
  ∑' n : ℤ, f n = ∑' n : ℤ, (𝓕 (⇑f)) n := by
-- proof
  have h := SchwartzMap.tsum_eq_tsum_fourier f 0
  simp only [zero_add] at h
  rw [h]
  congr 1
  ext n
  simp only [QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one]
  rfl


/--
[poisson_summation](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FourierAnalysis.lean)
-/
public abbrev FourierAnalysis.poisson_summation := @_root_.poisson_summation_path



/--
[euler_reflection_formula](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FourierAnalysis.lean)
-/
@[path]
private lemma euler_reflection_formula_path
  {s : ℂ} :
-- imply
  Complex.Gamma s * Complex.Gamma (1 - s) = ↑Real.pi / Complex.sin (↑Real.pi * s) :=
-- proof
  Complex.Gamma_mul_Gamma_one_sub s


-- created on 2026-10-23
-- updated on 2026-12-30