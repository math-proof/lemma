module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
open MeasureTheory Measure Set
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[radon_nikodym_withDensity](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/RadonNikodym.lean)
-/
@[path]
private lemma main
  {𝓕 : MeasurableSpace Ω}
  {μ ν : Measure Ω}
  [HaveLebesgueDecomposition ν μ]
-- given
  (hac : ν ≪ μ) :
-- imply
  μ.withDensity (ν.rnDeriv μ) = ν :=
-- proof
  Measure.withDensity_rnDeriv_eq ν μ hac


/--
[radon_nikodym_withDensity](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/RadonNikodym.lean)
-/
public abbrev radon_nikodym_withDensity := @_root_.main

/--
[radon_nikodym_setLIntegral'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/RadonNikodym.lean)
-/
@[path]
private lemma radon_nikodym_setLIntegral'_path
  {𝓕 : MeasurableSpace Ω}
  {μ ν : Measure Ω}
  [HaveLebesgueDecomposition ν μ]
  [SFinite μ]
  {A : Set Ω}
-- given
  (hac : ν ≪ μ) :
-- imply
  ∫⁻ x in A, ν.rnDeriv μ x ∂μ = ν A :=
-- proof
  Measure.setLIntegral_rnDeriv hac A


-- created on 2026-10-23
-- updated on 2026-12-30