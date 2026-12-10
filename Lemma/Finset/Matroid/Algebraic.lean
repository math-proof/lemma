module
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.Matroid.Algebraic.Part2
open Matroid


/--
[AlgebraicRepresentation.toIsAlgebraicOver](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Matroid/Algebraic.lean)
-/
@[path]
private lemma toIsAlgebraicOver
  {K : Type u} [Field K]
  {E : Type v}
  {M : Matroid E}
  {self : AlgebraicRepresentation.{u, v, max u v} K M} :
-- imply
  IsAlgebraicOver K M :=
-- proof
  ⟨self⟩

/--
[AlgebraicRepresentationSomeField.toIsAlgebraic](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Matroid/Algebraic.lean)
-/
@[path]
private lemma main
  {E : Type v}
  {M : Matroid E}
  {self : AlgebraicRepresentationSomeField M} :
-- imply
  IsAlgebraic M :=
-- proof
  ⟨self⟩


-- created on 2026-10-20
-- updated on 2026-12-10
