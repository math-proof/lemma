module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
open Matrix Module Polynomial


/--
attribute generated:
- [path](?lemma=Int.IsSemisimple.SquarefreeCharpoly)

[isSemisimple_of_squarefree_charpoly](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/Diagonalization.lean)
-/
@[path]
private lemma main
  [Field K]
  [AddCommGroup V]
  [Module K V]
  [FiniteDimensional K V]
  {f : End K V}
-- given
  (h : Squarefree f.charpoly) :
-- imply
  f.IsSemisimple :=
-- proof
  End.isSemisimple_of_squarefree_aeval_eq_zero h f.aeval_self_charpoly


-- created on 2026-10-23
-- updated on 2026-12-20
