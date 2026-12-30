module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.Analysis.Fourier.Scaling.Part2
public import Lemma.Real.Fourier_UFnMul.eq.SMulFourier.of.Ne_0
open scoped FourierTransform
open MeasureTheory
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[Scaling](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Fourier/Scaling.lean)
-/
@[path]
private lemma main
-- given
  {a : ℝ}
  (ha : 0 < a)
  (f : ℝ → ℂ)
  (y : ℝ) :
-- imply
  FourierTransform.fourier (fun x => f (a * x)) y =
    ((a : ℂ)⁻¹) • FourierTransform.fourier f (y / a) := by
-- proof
  rw [fourier_comp_mul_left (ne_of_gt ha) f y, abs_of_pos ha]
  simp [Complex.real_smul, Complex.ofReal_inv, smul_eq_mul]


-- created on 2026-10-10
-- updated on 2026-12-30