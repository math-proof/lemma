module
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.SimpleGraph.Johnson
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open SimpleGraph


/--
[johnsonGraph_adj_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/Johnson.lean)
-/
@[path]
private lemma main
  {n k : ℕ}
  {s t : {s : Finset (Fin n) // s.card = k}} :
-- imply
  (johnsonGraph n k).Adj s t ↔ (s.val ∩ t.val).card + 1 = k :=
-- proof
  Iff.rfl

/--
[johnsonGraph_adj_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/Johnson.lean)
-/
public abbrev SimpleGraph.johnsonGraph_adj_iff := @_root_.main


-- created on 2026-10-20
-- updated on 2026-12-26
