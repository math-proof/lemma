module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.QCohSpecEquiv.Part2
open AlgebraicGeometry CategoryTheory
public section


/--
[tilde_isQuasicoherent](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/QCohSpecEquiv.lean)
-/
@[path]
private lemma main
  {R : CommRingCat.{u}}
  {M : ModuleCat.{u} R} :
-- imply
  (tilde M).IsQuasicoherent :=
-- proof
  inferInstance

/--
[tilde_essImage_iff_isIso_counit](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/QCohSpecEquiv.lean)
-/
@[path]
private lemma tilde_essImage_iff_isIso_counit_aux
  {R : CommRingCat.{u}}
  {M : (Spec (.of R)).Modules} :
-- imply
  (tilde.functor R).essImage M ↔ IsIso M.fromTildeΓ :=
-- proof
  isIso_fromTildeΓ_iff.symm

/--
[tilde_counit_isIso_of_presentation](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/QCohSpecEquiv.lean)
-/
@[path]
private lemma tilde_counit_isIso_of_presentation_aux
  {R : CommRingCat.{u}}
  {M : (Spec R).Modules}
  {P : M.Presentation} :
-- imply
  IsIso M.fromTildeΓ :=
-- proof
  isIso_fromTildeΓ_of_presentation M P


lemma tilde_isQuasicoherent
  {R : CommRingCat.{u}}
  {M : ModuleCat.{u} R} :
-- imply
  (tilde M).IsQuasicoherent :=
-- proof
  main


lemma tilde_essImage_iff_isIso_counit
  {R : CommRingCat.{u}}
  {M : (Spec (.of R)).Modules} :
-- imply
  (tilde.functor R).essImage M ↔ IsIso M.fromTildeΓ :=
-- proof
  tilde_essImage_iff_isIso_counit_aux


lemma tilde_counit_isIso_of_presentation
  {R : CommRingCat.{u}}
  {M : (Spec R).Modules}
  {P : M.Presentation} :
-- imply
  IsIso M.fromTildeΓ :=
-- proof
  tilde_counit_isIso_of_presentation_aux (P := P)


-- created on 2026-10-23
