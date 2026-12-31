import Mathlib
import Initialize.Tactic.Attr.Basic
import Instance.v1.Atlas.AlgebraicGeometryI.code.OpenSubvariety
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits


open AlgebraicGeometry

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/--
[isSeparated_openSubscheme](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/OpenSubvariety.lean)
-/
@[path]
private lemma isSeparated_openSubscheme
  {S : Scheme.{u}}
  {X : Scheme.{u}}
  [X.IsSeparated]
  {U : X.Opens} :
-- imply
  Scheme.IsSeparated (↑U : Scheme) := by
-- proof
  constructor
  rw [show terminal.from (↑U : Scheme) = U.ι ≫ terminal.from X from terminal.hom_ext _ _]
  infer_instance


/--
[locallyOfFiniteType_openSubscheme](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/OpenSubvariety.lean)
-/
@[path]
private lemma locallyOfFiniteType_openSubscheme
  {S : Scheme.{u}}
  {X : Scheme.{u}}
  [X.Over S]
  {U : X.Opens}
  [LocallyOfFiniteType (X ↘ S)] :
-- imply
  LocallyOfFiniteType ((↑U : Scheme) ↘ S) := by
-- proof
  show LocallyOfFiniteType (U.ι ≫ (X ↘ S))
  infer_instance


/--
[quasiCompact_openSubscheme](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/OpenSubvariety.lean)
-/
@[path]
private lemma quasiCompact_openSubscheme
  {S : Scheme.{u}}
  {X : Scheme.{u}}
  [X.Over S]
  {U : X.Opens}
  [IsLocallyNoetherian S]
  [LocallyOfFiniteType (X ↘ S)]
  [QuasiCompact (X ↘ S)] :
-- imply
  QuasiCompact ((↑U : Scheme) ↘ S) := by
-- proof
  show QuasiCompact (U.ι ≫ (X ↘ S))
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ S)
  infer_instance


/--
[isAlgebraicVariety_openSubscheme](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/OpenSubvariety.lean)
-/
@[path]
private lemma isAlgebraicVariety_openSubscheme
  {S : Scheme.{u}}
  {X : Scheme.{u}}
  [X.Over S]
  [IsLocallyNoetherian S]
  [hX : IsAlgebraicVariety (S := S) X]
  {U : X.Opens} :
-- imply
  @IsAlgebraicVariety S (↑U : Scheme) (openSubschemeOver X U) ‹_› where
    isReduced := isReduced_openSubscheme X U
    isSeparated := isSeparated_openSubscheme (S := S) (X := X) (U := U)
    locallyOfFiniteType := locallyOfFiniteType_openSubscheme (X := X) (U := U)
    quasiCompact := quasiCompact_openSubscheme (X := X) (U := U)


-- created on 2026-10-23
