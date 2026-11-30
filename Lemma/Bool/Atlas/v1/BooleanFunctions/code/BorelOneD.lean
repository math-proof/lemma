module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.BooleanFunctions.code.BorelOneD
open MeasureTheory ProbabilityTheory Real Set GaussianStability
public section


/--
[thresholdAtLevel_range](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/BorelOneD.lean)
-/
@[path]
private lemma main
  {t : ℝ}
  {x : ℝ} :
-- imply
  thresholdAtLevel t x ∈ Icc (-1 : ℝ) 1 := by
-- proof
  simp only [thresholdAtLevel]
  split_ifs <;> norm_num

/--
[thresholdFn_range](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/BorelOneD.lean)
-/
@[path]
private lemma thresholdFn_range
  {c : ℝ}
  {x : ℝ} :
-- imply
  thresholdFn c x ∈ Icc (-1 : ℝ) 1 := by
-- proof
  unfold thresholdFn
  exact main _ x


-- created on 2026-10-23
-- updated on 2026-11-30
