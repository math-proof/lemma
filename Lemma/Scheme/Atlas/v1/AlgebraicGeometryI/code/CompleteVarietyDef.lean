module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.CompleteVarietyDef
open CategoryTheory AlgebraicGeometry


/--
[isComplete_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CompleteVarietyDef.lean)
-/
@[path]
private lemma main
  {X S : Scheme.{u}} [X.Over S] :
-- imply
  IsComplete X S ↔ IsSeparated (X ↘ S) ∧ UniversallyClosed (X ↘ S) ∧ LocallyOfFiniteType (X ↘ S) :=
-- proof
  isProper_iff (X ↘ S)

/--
[IsComplete.mk'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CompleteVarietyDef.lean)
-/
@[path]
private lemma mk'
  {X S : Scheme.{u}} [X.Over S] [IsSeparated (X ↘ S)] [UniversallyClosed (X ↘ S)] [LocallyOfFiniteType (X ↘ S)] :
-- imply
  IsComplete X S :=
-- proof
  ⟨⟩

/--
[IsComplete.isSeparated](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CompleteVarietyDef.lean)
-/
@[path]
private lemma isSeparated
  {X S : Scheme.{u}} [X.Over S]
-- given
  (h : IsComplete X S) :
-- imply
  IsSeparated (X ↘ S) :=
-- proof
  h.toIsSeparated

/--
[IsComplete.universallyClosed](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CompleteVarietyDef.lean)
-/
@[path]
private lemma universallyClosed
  {X S : Scheme.{u}} [X.Over S]
-- given
  (h : IsComplete X S) :
-- imply
  UniversallyClosed (X ↘ S) :=
-- proof
  h.toUniversallyClosed

/--
[IsComplete.locallyOfFiniteType](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CompleteVarietyDef.lean)
-/
@[path]
private lemma locallyOfFiniteType
  {X S : Scheme.{u}} [X.Over S]
-- given
  (h : IsComplete X S) :
-- imply
  LocallyOfFiniteType (X ↘ S) :=
-- proof
  h.toLocallyOfFiniteType


-- created on 2026-10-23
-- updated on 2026-12-12
