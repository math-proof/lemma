import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Fourier.FourierLaplace
open Fourier.FourierLaplace MeasureTheory


/--
[FourierLaplace](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Fourier/FourierLaplace.lean)
-/
@[path]
private lemma main
  {f : ℝ → ℂ}
-- given
  (h_f : Integrable f)
  (h_fc : HasCompactSupport f) :
-- imply
  Differentiable ℂ (fourierLaplace f) := by
-- proof
  apply differentiable_fourierLaplace h_f h_fc


-- created on 2026-10-10
-- updated on 2026-12-16
