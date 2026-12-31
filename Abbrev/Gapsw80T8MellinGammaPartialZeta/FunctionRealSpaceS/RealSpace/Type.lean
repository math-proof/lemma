module
public import Mathlib
@[expose] public section


namespace P2MW.S_NumberField_exists_completedDedekindZeta_package.FLT.Gapsw80T8MellinGammaPartialZeta

open _root_.NumberField.mixedEmbedding in
noncomputable abbrev gapsw80_t8_fderiv_sq (K : Type) [Field K] [NumberField K] (σ : realSpace K) : realSpace K →L[ℝ] realSpace K :=
  .pi fun w ↦ (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 * σ w)).comp (.proj w)

end P2MW.S_NumberField_exists_completedDedekindZeta_package.FLT.Gapsw80T8MellinGammaPartialZeta
