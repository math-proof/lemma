module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.SimpleGraph.SimplexGraph
open scoped symmDiff
open SimpleGraph
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[adj_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/SimplexGraph.lean)
-/
@[path]
private lemma main
  [DecidableEq V]
  {G : SimpleGraph V}
  {x y : SimplexVertex G} :
-- imply
  (simplexGraph G).Adj x y ↔ (x.val ∆ y.val).card = 1 :=
-- proof
  Iff.rfl


/--
[adj_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/SimplexGraph.lean)
-/
public abbrev SimpleGraph.adj_iff := @_root_.main


/--
[empty_adj_singleton](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/SimplexGraph.lean)
-/
@[path]
private lemma empty_adj_singleton_path
  [DecidableEq V]
  {G : SimpleGraph V}
  {v : V} :
-- imply
  (simplexGraph G).Adj (emptyVertex G) (singletonVertex G v) := by
-- proof
  change ((∅ : Finset V) ∆ ({v} : Finset V)).card = 1
  rw [Finset.symmDiff_def]
  simp


-- created on 2026-10-20
-- updated on 2026-12-30