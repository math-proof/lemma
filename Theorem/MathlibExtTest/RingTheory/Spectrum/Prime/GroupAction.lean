/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/RingTheory/Spectrum/Prime/GroupAction.lean -/
module

public import Lemma.Int.Spectrum.Prime.GroupAction
open scoped Pointwise

/-!
# Tests for group actions on prime spectra
-/

public section


namespace N150Test

example {G R : Type*} [Group G] [CommSemiring R] [MulSemiringAction G R] :
    MulAction G (PrimeSpectrum R) :=
  inferInstance

example {G R : Type*} [Group G] [CommSemiring R] [MulSemiringAction G R]
    (g : G) (p : PrimeSpectrum R) :
    (g • p).asIdeal = g • p.asIdeal :=
  PrimeSpectrum.smul_asIdeal (g := g) (p := p)

example {G R : Type*} [Group G] [CommSemiring R] [MulSemiringAction G R]
    (p : PrimeSpectrum R) : (1 : G) • p = p :=
  one_smul _ _

example {G R : Type*} [Group G] [CommSemiring R] [MulSemiringAction G R]
    (g h : G) (p : PrimeSpectrum R) :
    (g * h) • p = g • h • p :=
  mul_smul _ _ _

end N150Test
