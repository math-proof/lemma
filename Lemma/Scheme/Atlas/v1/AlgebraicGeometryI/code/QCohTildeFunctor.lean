module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
open Submodule
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[element_zero_of_localization_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/QCohTildeFunctor.lean)
-/
@[path]
private lemma main
  [CommRing R]
  [AddCommGroup N]
  [Module R N]
  {n : N}
-- given
  (h : ∀ (P : Ideal R) [P.IsMaximal], LocalizedModule.mkLinearMap P.primeCompl N n = 0) :
-- imply
  n = 0 :=
-- proof
  @Module.eq_of_localization_maximal R N _ _ _
    (fun P _ => LocalizedModule P.primeCompl N)
    (fun P _ => inferInstance) (fun P _ => inferInstance)
    (fun P _ => LocalizedModule.mkLinearMap P.primeCompl N)
    (fun P _ => inferInstance)
    n 0 (fun P _ => by rw [h P, map_zero])


/--
[element_zero_of_localization_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/QCohTildeFunctor.lean)
-/
public abbrev QCohTildeFunctor.element_zero_of_localization_zero := @_root_.main



/--
[localization_localization_isLocalization'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/QCohTildeFunctor.lean)
-/
@[path]
private lemma localization_localization_isLocalization'_path
  [CommRing R]
  {M : Submonoid R}
  [CommRing S]
  [Algebra R S]
  [IsLocalization M S]
  {N : Submonoid S}
  {T : Type*}
  [CommRing T]
  [Algebra R T]
  [Algebra S T]
  [IsScalarTower R S T]
  [IsLocalization N T] :
-- imply
  IsLocalization (IsLocalization.localizationLocalizationSubmodule M N) T :=
-- proof
  IsLocalization.localization_localization_isLocalization M N T


-- created on 2026-10-23
-- updated on 2026-12-30