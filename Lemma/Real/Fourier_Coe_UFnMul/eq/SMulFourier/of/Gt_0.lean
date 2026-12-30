module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.Analysis.Fourier.Scaling.Part2
public import Lemma.Real.Fourier_UFnMul.eq.SMulFourier.of.Gt_0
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
  (f : SchwartzMap ℝ ℂ)
  (y : ℝ) :
-- imply
  FourierTransform.fourier (fun x => (f : ℝ → ℂ) (a * x)) y =
    ((a : ℂ)⁻¹) • FourierTransform.fourier (f : ℝ → ℂ) (y / a) :=
-- proof
  Real.fourier_comp_mul_left_of_pos ha (f : ℝ → ℂ) y


-- created on 2026-10-10
-- updated on 2026-12-30