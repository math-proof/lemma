module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.ProbabilisticMethodsInCombinatorics.code.Chapter7.RandomGraphs
open Finset BigOperators RandomGraphs
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[notTriangleEvent_isDecreasing](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter7/RandomGraphs.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {t : Triple n} :
-- imply
  IsDecreasing (notTriangleEvent t) := by
-- proof
  intro G H hG hHG
  simp only [notTriangleEvent, Set.mem_setOf_eq] at *
  intro ⟨h1, h2, h3⟩
  exact hG ⟨hHG _ h1, hHG _ h2, hHG _ h3⟩


-- created on 2026-10-23
-- updated on 2026-12-30