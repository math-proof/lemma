module
public import Initialize.Tactic.Attr.Basic
public import Def.Probability.DomainAttraction
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal


/--
[measureConv_dirac_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/StableConstruction.lean)
-/
@[path]
private lemma main :
-- imply
  measureConv (Measure.dirac (0 : ℝ)) (Measure.dirac (0 : ℝ)) = Measure.dirac 0 := by
-- proof
  simp [measureConv, Measure.dirac_prod_dirac]

/--
[measureConv_dirac_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/StableConstruction.lean)
-/
public abbrev ProbabilityTheory.measureConv_dirac_zero := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-29
