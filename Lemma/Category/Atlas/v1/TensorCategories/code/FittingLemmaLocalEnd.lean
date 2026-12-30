module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Class.v1.Atlas.TensorCategories.code.FittingLemmaLocalEnd
open CategoryTheory CategoryTheory.Limits
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[endRing_isArtinian](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/FittingLemmaLocalEnd.lean)
-/
@[path]
private lemma main
  {k : Type w}
  [Field k]
  {C : Type u}
  [Category.{v} C]
  [Preadditive C]
  [Linear k C]
  {P : C}
  [FiniteDimensional k (End P)] :
-- imply
  IsArtinianRing (End P) :=
-- proof
  isArtinian_of_tower k (inferInstance : IsArtinian k (End P))


-- created on 2026-10-23
-- updated on 2026-12-30