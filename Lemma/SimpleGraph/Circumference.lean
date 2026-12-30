module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.Combinatorics.SimpleGraph.Circumference.Part2
open SimpleGraph
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[mem_cycleLengths](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/Circumference.lean)
-/
@[path]
private lemma main
  {G : SimpleGraph α}
  {m : ℕ} :
-- imply
  m ∈ G.cycleLengths ↔ ∃ (a : α) (w : G.Walk a a), w.IsCycle ∧ w.length = m := by
-- proof
  apply SimpleGraph.mem_cycleLengths


/--
[mem_cycleLengths](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/Circumference.lean)
-/
public abbrev mem_cycleLengths_eq := @_root_.main

/--
[mem_oddCycleLengths](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/Circumference.lean)
-/
@[path]
private lemma mem_oddCycleLengths_eq_path
  {G : SimpleGraph α}
  {m : ℕ} :
-- imply
  m ∈ G.oddCycleLengths ↔ m ∈ G.cycleLengths ∧ Odd m := by
-- proof
  apply SimpleGraph.mem_oddCycleLengths


-- created on 2026-10-20
-- updated on 2026-12-30