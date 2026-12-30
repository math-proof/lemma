module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.DifferentialAnalysis.code.FourierTransformation
open MeasureTheory SchwartzMap FourierTransformation
open scoped FourierTransform ComplexInnerProductSpace
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[fourier_continuousLinearMap](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/FourierTransformation.lean)
-/
@[path]
private lemma main
  [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
  [MeasurableSpace V]
  [BorelSpace V]
  [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] :
-- imply
  ∃ T : 𝓢(V, F) →L[ℂ] 𝓢(V, F), ∀ f : 𝓢(V, F), T f = 𝓕 f :=
-- proof
  ⟨SchwartzMap.fourierTransformCLM ℂ, fun _ => rfl⟩


-- created on 2026-10-23
-- updated on 2026-12-30