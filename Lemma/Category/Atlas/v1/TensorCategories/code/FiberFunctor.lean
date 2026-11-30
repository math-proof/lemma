module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.TensorCategories.code.FiberFunctor
open CategoryTheory MonoidalCategory TensorCategories
public section


/--
[FiberFunctor.isFaithful_1_21](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/FiberFunctor.lean)
-/
@[path]
private lemma main
  {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  {FF : FiberFunctor k C} :
-- imply
  FF.F.Faithful :=
-- proof
  FF.faithful

/--
[FiberFunctor.isLeftExact_1_21](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/FiberFunctor.lean)
-/
@[path]
private lemma isLeftExact_aux
  {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  {FF : FiberFunctor k C} :
-- imply
  FF.F.PreservesMonomorphisms :=
-- proof
  FF.preservesMono

/--
[FiberFunctor.isRightExact_1_21](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/FiberFunctor.lean)
-/
@[path]
private lemma isRightExact_aux
  {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  {FF : FiberFunctor k C} :
-- imply
  FF.F.PreservesEpimorphisms :=
-- proof
  FF.preservesEpi


lemma TensorCategories.FiberFunctor.isFaithful_1_21
  {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  {FF : FiberFunctor k C} :
-- imply
  FF.F.Faithful :=
-- proof
  main


lemma TensorCategories.FiberFunctor.isLeftExact_1_21
  {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  {FF : FiberFunctor k C} :
-- imply
  FF.F.PreservesMonomorphisms :=
-- proof
  isLeftExact_aux


lemma TensorCategories.FiberFunctor.isRightExact_1_21
  {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  {FF : FiberFunctor k C} :
-- imply
  FF.F.PreservesEpimorphisms :=
-- proof
  isRightExact_aux


-- created on 2026-10-23
