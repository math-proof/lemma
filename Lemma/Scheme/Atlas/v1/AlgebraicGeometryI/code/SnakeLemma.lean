module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.SnakeLemma
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open CategoryTheory CategoryTheory.Limits SnakeLemma


/--
[snake_lemma_exact](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SnakeLemma.lean)
-/
@[path]
private lemma main
  {C : Type u} [Category.{v} C] [Abelian C]
  {S : ShortComplex.SnakeInput C} :
-- imply
  S.composableArrows.Exact :=
-- proof
  S.snake_lemma

/--
[snake_lemma_exact](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SnakeLemma.lean)
-/
public abbrev SnakeLemma.snake_lemma_exact := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-26
