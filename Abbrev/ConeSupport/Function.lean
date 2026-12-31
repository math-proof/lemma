module
public import Abbrev.v1.Atlas.DifferentialAnalysis.code.WavefrontSet
@[expose] public section


namespace ConeSupport

open scoped SchwartzMap FourierTransform in
/-- The continuous linear embedding of Schwartz functions into the space of
tempered distributions. -/
noncomputable abbrev schwEmbed {n : ℕ} : 𝓢(E n, ℂ) →L[ℂ] 𝓢'(E n, ℂ) :=
  SchwartzMap.toTemperedDistributionCLM (E n) ℂ

end ConeSupport
