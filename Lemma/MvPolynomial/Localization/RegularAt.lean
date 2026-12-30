module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.RingTheory.Localization.RegularAt.Part2
open FractionRing
open MvPolynomial
open AffineCoordinateRing
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[isRegularAt_algebraMap](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/Localization/RegularAt.lean)
-/
@[path]
private lemma isRegularAt_algebraMap_path
  [CommRing A] [CommRing K] [Nontrivial K]
  {ev : A →+* K}
  {a : A} :
-- imply
  IsRegularAt ev (algebraMap A (FractionRing A) a) := by
-- proof
  refine ⟨1, by simp, ?_⟩
  simp


/--
[isRegularAt_algebraMap](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/Localization/RegularAt.lean)
-/
public abbrev FractionRing.isRegularAt_algebraMap := @_root_.main


/--
[isRegularAt_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/Localization/RegularAt.lean)
-/
@[path]
private lemma isRegularAt_zero_path
  [CommRing A] [CommRing K] [Nontrivial K]
  {ev : A →+* K} :
-- imply
  IsRegularAt ev 0 := by
-- proof
  simpa only [map_zero] using isRegularAt_algebraMap_path ev 0


/--
[isRegularAt_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/Localization/RegularAt.lean)
-/
public abbrev FractionRing.isRegularAt_zero := @_root_.isRegularAt_zero_path


/--
[isRegularAt_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/Localization/RegularAt.lean)
-/
@[path]
private lemma isRegularAt_one_path
  [CommRing A] [CommRing K] [Nontrivial K]
  {ev : A →+* K} :
-- imply
  IsRegularAt ev 1 := by
-- proof
  simpa only [map_one] using isRegularAt_algebraMap_path ev 1


/--
[isRegularAt_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/Localization/RegularAt.lean)
-/
public abbrev FractionRing.isRegularAt_one := @_root_.isRegularAt_one_path


/--
[evalAt_mk](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/Localization/RegularAt.lean)
-/
@[path]
private lemma evalAt_mk_path
  [Field K]
  {X : Set (σ → K)}
  {P : X}
  {f : MvPolynomial σ K} :
-- imply
  evalAt X P (Ideal.Quotient.mk _ f) = MvPolynomial.aeval P.1 f :=
-- proof
  Ideal.Quotient.lift_mk _ _ _


/--
[evalAt_mk](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/Localization/RegularAt.lean)
-/
public abbrev MvPolynomial.MvPolynomial.AffineCoordinateRing.evalAt_mk := @_root_.evalAt_mk_path


/--
[isRegularAt_algebraMap](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/Localization/RegularAt.lean)
-/
@[path]
private lemma isRegularAt_algebraMap_path
  [CommRing A] [CommRing K] [Nontrivial K]
  {ev : A →+* K}
  {a : A} :
-- imply
  IsRegularAt ev (algebraMap A (FractionRing A) a) :=
-- proof
  main (evalAt X P) a


-- created on 2026-10-20
-- updated on 2026-12-30