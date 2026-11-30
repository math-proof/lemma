module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.HighDimensionalStatistics.code.Chapter3.Def_3_10
open MeasureTheory Set Chapter3
public section


/--
[sobolevCoeff_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter3/Def_3_10.lean)
-/
@[path]
private lemma main
  {β : ℝ}
  {j : ℕ} :
-- imply
  0 ≤ sobolevCoeff β j := by
-- proof
  unfold sobolevCoeff
  split
  · exact Real.rpow_nonneg (Nat.cast_nonneg j) β
  · exact Real.rpow_nonneg (Nat.cast_nonneg (j - 1)) β

/--
[sobolevCoeff_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter3/Def_3_10.lean)
-/
@[path]
private lemma left
  {β : ℝ}
-- given
  (hβ : β ≠ 0) :
-- imply
  sobolevCoeff β 1 = 0 := by
-- proof
  unfold sobolevCoeff
  simp [Real.zero_rpow hβ]


lemma Chapter3.sobolevCoeff_nonneg
  {β : ℝ}
  {j : ℕ} :
-- imply
  0 ≤ sobolevCoeff β j :=
-- proof
  main


lemma Chapter3.sobolevCoeff_one
  {β : ℝ}
-- given
  (hβ : β ≠ 0) :
-- imply
  sobolevCoeff β 1 = 0 :=
-- proof
  left hβ


-- created on 2026-10-23
