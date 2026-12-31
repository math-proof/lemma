import Mathlib
import Initialize.Tactic.Attr.Basic
import Def.v1.Atlas.CombinatorialOptimization.code.Matching.Tutte
open SimpleGraph


open SimpleGraph

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/--
[oddComponentCount_le_ncard_of_isPerfectMatching](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/CombinatorialOptimization/code/Matching/Tutte.lean)
-/
@[path]
private lemma oddComponentCount_le_ncard_of_isPerfectMatching
  [Finite V]
  {G : SimpleGraph V}
  {M : G.Subgraph}
  {X : Set V}
-- given
  (hM : M.IsPerfectMatching) :
-- imply
  G.oddComponentCount X ≤ X.ncard := by
-- proof
  have := SimpleGraph.not_isTutteViolator_of_isPerfectMatching hM X
  unfold IsTutteViolator at this
  unfold oddComponentCount
  omega


/--
[isPerfectMatching_of_oddComponentCount_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/CombinatorialOptimization/code/Matching/Tutte.lean)
-/
@[path]
private lemma isPerfectMatching_of_oddComponentCount_le
  [Finite V]
  {G : SimpleGraph V}
-- given
  (h : ∀ X : Set V, G.oddComponentCount X ≤ X.ncard) :
-- imply
  ∃ M : G.Subgraph, M.IsPerfectMatching := by
-- proof
  rw [SimpleGraph.tutte]
  intro X
  unfold IsTutteViolator
  have := h X
  unfold oddComponentCount at this
  omega


/--
[tutte_theorem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/CombinatorialOptimization/code/Matching/Tutte.lean)
-/
@[path]
private lemma tutte_theorem
  [Finite V]
  {G : SimpleGraph V} :
-- imply
  (∃ M : G.Subgraph, M.IsPerfectMatching) ↔ ∀ X : Set V, G.oddComponentCount X ≤ X.ncard := by
-- proof
  constructor
  · intro ⟨M, hM⟩ X
    exact oddComponentCount_le_ncard_of_isPerfectMatching hM
  · exact isPerfectMatching_of_oddComponentCount_le


-- created on 2026-10-23
