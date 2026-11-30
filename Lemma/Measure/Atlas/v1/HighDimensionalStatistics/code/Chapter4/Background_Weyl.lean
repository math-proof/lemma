module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.HighDimensionalStatistics.code.Chapter4.Background_Weyl
open Matrix Real Finset
public section


/--
[matrixOpNorm_neg_sub](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter4/Background_Weyl.lean)
-/
@[path]
private lemma main
  {d T : ℕ}
  {A B : Matrix (Fin d) (Fin T) ℝ} :
-- imply
  matrixOpNorm (B - A) = matrixOpNorm (A - B) := by
-- proof
  unfold matrixOpNorm
  rw [show B - A = -(A - B) from (neg_sub A B).symm, map_neg,
    show (-toEuclideanLin (A - B)).toContinuousLinearMap =
      -(toEuclideanLin (A - B)).toContinuousLinearMap from map_neg _ _,
    ContinuousLinearMap.opNorm_neg]


-- created on 2026-10-23
-- updated on 2026-11-30
