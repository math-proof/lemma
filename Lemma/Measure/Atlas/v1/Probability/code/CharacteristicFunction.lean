import Mathlib
import Initialize.Tactic.Attr.Basic
import Def.Probability.CharacteristicFunction
open MeasureTheory Complex ProbabilityTheory


open ProbabilityTheory

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/--
[charFun_eq_measureTheory_charFun](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/CharacteristicFunction.lean)
-/
@[path]
private lemma charFun_eq_measureTheory_charFun
  {μ : Measure ℝ}
  {t : ℝ} :
-- imply
  ProbabilityTheory.charFun μ t = MeasureTheory.charFun μ t := by
-- proof
  simp only [ProbabilityTheory.charFun, MeasureTheory.charFun_apply_real]
  congr 1 with x
  ring_nf


-- created on 2026-10-23
