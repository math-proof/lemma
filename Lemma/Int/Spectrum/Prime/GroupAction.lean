module
public import Mathlib.RingTheory.Spectrum.Prime.Basic
public import Initialize.Tactic.Attr.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open scoped Pointwise


/--
[smul_asIdeal](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/Spectrum/Prime/GroupAction.lean)
-/
@[path]
private lemma main
  [Group G]
  [CommSemiring R]
  [MulSemiringAction G R]
  {g : G}
  {p : PrimeSpectrum R} :
-- imply
  (g • p).asIdeal = g • p.asIdeal :=
-- proof
  rfl

/--
[smul_asIdeal](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/Spectrum/Prime/GroupAction.lean)
-/
public abbrev PrimeSpectrum.smul_asIdeal := @_root_.main


-- created on 2026-10-20
-- updated on 2026-12-25
