module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.RingTheory.FractionalIdeal.Spectrum
open scoped nonZeroDivisors Pointwise
open PrimeSpectrum
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[smul_asIdeal_coe](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/FractionalIdeal/Spectrum.lean)
-/
@[path]
private lemma main
  [Group G] [CommRing R] [IsDomain R] [CommRing K] [MulSemiringAction G R] [Algebra R K] [IsFractionRing R K]
  {g : G}
  {p : PrimeSpectrum R} :
-- imply
  FractionalIdeal.coeIdeal (S := R⁰) (P := K) (g • p).asIdeal =
      g • FractionalIdeal.coeIdeal (S := R⁰) (P := K) p.asIdeal := by
-- proof
  rw [smul_asIdeal, FractionalIdeal.smul_coeIdeal]


-- created on 2026-10-20
-- updated on 2026-12-30