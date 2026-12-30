module
public import Mathlib
@[expose] public section


namespace P2MW.S_NumberField_exists_completedDedekindZeta_package.FLT.Gapsw80T9ClassSumA1Closure

open _root_.Complex _root_.NumberField.InfinitePlace in
noncomputable abbrev gapsw80_t9_gammaFactor (K : Type) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K

end P2MW.S_NumberField_exists_completedDedekindZeta_package.FLT.Gapsw80T9ClassSumA1Closure
