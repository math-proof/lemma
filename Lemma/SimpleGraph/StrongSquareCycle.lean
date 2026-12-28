module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.SimpleGraph.StrongSquareCycle
import all Def.Combinatorics.SimpleGraph.StrongSquareCycle
open SimpleGraph


/--
[hasStrongSquareCycle_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/StrongSquareCycle.lean)
-/
@[path]
private lemma main
  [Fintype V] [DecidableEq V]
  {G : SimpleGraph V}
  {x : V} :
-- imply
  G.HasStrongSquareCycle x ↔
    ∃ p : G.square.Walk x x, p.IsHamiltonianCycle ∧
    G.Adj x p.snd ∧ G.Adj p.penultimate x :=
-- proof
  Iff.rfl


-- created on 2026-10-20
-- updated on 2026-12-28
