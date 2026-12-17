import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Fourier.FourierLaplace
open Fourier.FourierLaplace MeasureTheory
open Complex (I)


/--
[FourierLaplace](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Fourier/FourierLaplace.lean)
-/
@[path]
private lemma main
  {f : ℝ → ℂ}
-- given
  (h_f : Integrable f)
  (h_fc : HasCompactSupport f)
  (z : ℂ) :
-- imply
  HasDerivAt (fourierLaplace f)
    (∫ x : ℝ, f x * (-2 * (Real.pi : ℂ) * I * (x : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * I * (x : ℂ) * z))) z := by
-- proof
  apply hasDerivAt_fourierLaplace h_f h_fc


-- created on 2026-10-10
-- updated on 2026-12-17
