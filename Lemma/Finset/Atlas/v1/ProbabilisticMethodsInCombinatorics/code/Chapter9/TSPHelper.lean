module
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.ProbabilisticMethodsInCombinatorics.code.Chapter9.TSPHelper
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open MeasureTheory Metric Set Real Filter TSPHelper


/--
[volume_unitSquare](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter9/TSPHelper.lean)
-/
@[path]
private lemma main :
-- imply
  (volume : Measure (EuclideanSpace ℝ (Fin 2))) unitSquare = 1 := by
-- proof
  apply TSPHelper.volume_unitSquare

/--
[volume_unitSquare](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter9/TSPHelper.lean)
-/
public abbrev volume_unitSquare_eq := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-26
