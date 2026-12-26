module
public import Initialize.Tactic.Attr.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Matrix


/--
[rank_transpose](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/LinearAlgebra.lean)
-/
@[path]
private lemma main
  [Field F]
  [Fintype m]
  [Fintype n]
  [DecidableEq m]
  [DecidableEq n]
  {M : Matrix m n F} :
-- imply
  M.rank = Mᵀ.rank :=
-- proof
  M.rank_transpose.symm

/--
[rank_transpose](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/LinearAlgebra.lean)
-/
public abbrev LinearAlgebra.rank_transpose := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-25
