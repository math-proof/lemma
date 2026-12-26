module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Combinatorics.SimpleGraph.VertexTransitive
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open SimpleGraph


/--
[isVertexTransitive_of_subsingleton](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/VertexTransitive.lean)
-/
@[path]
private lemma main
  [Subsingleton V]
  {G : SimpleGraph V} :
-- imply
  G.IsVertexTransitive := by
-- proof
  apply G.isVertexTransitive_of_subsingleton

/--
[isVertexTransitive_of_subsingleton](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/VertexTransitive.lean)
-/
public abbrev isVertexTransitive_of_subsingleton_eq := @_root_.main


-- created on 2026-10-20
-- updated on 2026-12-26
