module
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
@[expose] public section


noncomputable def MetaMathlibExt.UniversalApprox.mollify (φ : ContDiffBump (0 : ℝ)) (σ : ℝ → ℝ) :
    ℝ → ℝ :=
  MeasureTheory.convolution (φ.normed MeasureTheory.volume) σ
    (ContinuousLinearMap.lsmul ℝ ℝ) MeasureTheory.volume
