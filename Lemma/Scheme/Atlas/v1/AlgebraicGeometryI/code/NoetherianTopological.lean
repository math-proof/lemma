module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.NoetherianTopological
open TopologicalSpace Set NoetherianTopological
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[primeSpectrum_noetherianSpace](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/NoetherianTopological.lean)
-/
@[path]
private lemma main
  {R : Type u}
  [CommSemiring R]
  [IsNoetherianRing R] :
-- imply
  NoetherianSpace (PrimeSpectrum R) :=
-- proof
  inferInstance


/--
[primeSpectrum_noetherianSpace](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/NoetherianTopological.lean)
-/
public abbrev NoetherianTopological.primeSpectrum_noetherianSpace := @_root_.main



/--
[noetherian_finite_minimalPrimes](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/NoetherianTopological.lean)
-/
@[path]
private lemma noetherian_finite_minimalPrimes_path
  {R : Type u}
  [CommSemiring R]
  [IsNoetherianRing R] :
-- imply
  (minimalPrimes R).Finite :=
-- proof
  minimalPrimes.finite_of_isNoetherianRing R


/--
[noetherian_finite_minimalPrimes](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/NoetherianTopological.lean)
-/
public abbrev NoetherianTopological.noetherian_finite_minimalPrimes := @_root_.noetherian_finite_minimalPrimes_path



/--
[sInf_minimalPrimes_eq_nilradical](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/NoetherianTopological.lean)
-/
@[path]
private lemma sInf_minimalPrimes_eq_nilradical_path
  {R : Type*}
  [CommSemiring R] :
-- imply
  sInf (minimalPrimes R) = nilradical R := by
-- proof
  show sInf (Ideal.minimalPrimes ⊥) = nilradical R
  rw [Ideal.sInf_minimalPrimes]
  rfl


/--
[sInf_minimalPrimes_eq_nilradical](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/NoetherianTopological.lean)
-/
public abbrev NoetherianTopological.sInf_minimalPrimes_eq_nilradical := @_root_.sInf_minimalPrimes_eq_nilradical_path



/--
[reduced_sInf_minimalPrimes](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/NoetherianTopological.lean)
-/
@[path]
private lemma reduced_sInf_minimalPrimes_path
  {R : Type*}
  [CommSemiring R]
  [IsReduced R] :
-- imply
  sInf (minimalPrimes R) = (⊥ : Ideal R) := by
-- proof
  rw [sInf_minimalPrimes_eq_nilradical_path]
  exact nilradical_eq_zero R


-- created on 2026-10-23
-- updated on 2026-12-30