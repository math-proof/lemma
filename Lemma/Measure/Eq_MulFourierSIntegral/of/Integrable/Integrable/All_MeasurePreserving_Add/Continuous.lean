module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.Analysis.Fourier.ConvolutionTheorem
open scoped Convolution
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[ConvolutionTheorem](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Fourier/ConvolutionTheorem.lean)
-/
@[path]
private lemma main
-- given
  {e : AddChar ℝ Circle}
  {μ : MeasureTheory.Measure ℝ} [MeasureTheory.SigmaFinite μ]
  {f g : ℝ → ℂ}
  (he : Continuous e)
  (hinv : ∀ a : ℝ, MeasureTheory.MeasurePreserving (fun x => a + x) μ μ)
  (hf : MeasureTheory.Integrable f μ)
  (hg : MeasureTheory.Integrable g μ)
  (w : ℝ) :
-- imply
  Fourier.fourierIntegral e μ
    (f ⋆[ContinuousLinearMap.lsmul ℂ ℂ, μ] g) w =
    Fourier.fourierIntegral e μ f w * Fourier.fourierIntegral e μ g w := by
-- proof
  apply Measure.Eq_MulFourierSIntegral.of.Integrable.Integrable.All_MeasurePreserving_Add.Continuous.convolution_theorem he hinv hf hg w


-- created on 2026-10-10
-- updated on 2026-12-30