module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.SimpleGraph.Clique
open SimpleGraph
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[indepNum_of_isEmpty](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/Clique.lean)
-/
@[path]
private lemma main
  {G : SimpleGraph V}
  [IsEmpty V] :
-- imply
  α(G) = 0 := by
-- proof
  apply SimpleGraph.indepNum_of_isEmpty


/--
[indepNum_of_isEmpty](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/Clique.lean)
-/
public abbrev indepNum_of_isEmpty_eq := @_root_.main

/--
[indepNum_pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/Clique.lean)
-/
@[path]
private lemma indepNum_pos_eq_path
  {G : SimpleGraph V}
  [Finite V]
  [Nonempty V] :
-- imply
  0 < α(G) := by
-- proof
  apply SimpleGraph.indepNum_pos


-- created on 2026-10-23
-- updated on 2026-12-30