module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.BooleanFunctions.code.EdgeExpansion
open BooleanAnalysis Bool


public abbrev BooleanAnalysis.WeightedRegularGraph.edgeExpansion_nonneg
  [Fintype V]
  [DecidableEq V]
  {G : WeightedRegularGraph V}
  {S : Finset V} :
-- imply
  G.edgeExpansion S ≥ 0 := by
-- proof
  unfold WeightedRegularGraph.edgeExpansion
  split_ifs with h
  · exact le_refl 0
  ·
    apply div_nonneg
    ·
      apply Finset.sum_nonneg
      intro x _
      apply Finset.sum_nonneg
      intro y _
      exact G.weight_nonneg x y
    ·
      apply mul_nonneg
      · exact le_of_lt G.degree_pos
      · exact Nat.cast_nonneg _

/--
[WeightedRegularGraph.edgeExpansion_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/EdgeExpansion.lean)
-/
@[path]
private lemma main
  [Fintype V]
  [DecidableEq V]
  {G : WeightedRegularGraph V}
  {S : Finset V} :
-- imply
  G.edgeExpansion S ≥ 0 := by
-- proof
  apply BooleanAnalysis.WeightedRegularGraph.edgeExpansion_nonneg


-- created on 2026-10-23
-- updated on 2026-12-14
