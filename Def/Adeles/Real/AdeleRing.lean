module
public import Mathlib
public import Abbrev.v1.Atlas.NumberTheoryI.code.Adeles

@[expose] public section

open NumberField IsDedekindDomain NumberField.Adeles

noncomputable def NumberField.Adeles.adelicAbsVal {K : Type*} [Field K] [NumberField K]
    (a : adeleRing (K := K)) : ℝ :=
  (∏ w : InfinitePlace K, ‖a.1 w‖ ^ w.mult) *
  (∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖a.2 v‖)
