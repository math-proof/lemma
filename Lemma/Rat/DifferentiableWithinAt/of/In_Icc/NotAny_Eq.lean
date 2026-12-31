import Mathlib
import Initialize.Tactic.Attr.Basic
import Mathlib.Topology.ContinuousOn
import Theorem.Analysis.Section_7_3
import Theorem.Analysis.Section_9_4.Part2
import Abbrev.Analysis.Section_9_8
import Theorem.Analysis.Section_10_1.Part2
import Abbrev.Analysis.Section_10_2
import Theorem.Analysis.Section_11_6
import Mathlib.Topology.Instances.Irrational
import Theorem.Analysis.Section_11_8.Part6
import Abbrev.Chapter11.Real.FunctionRealS.BoundedInterval.FunctionRealS
import Abbrev.Chapter11.Prop.FunctionRealS.BoundedInterval.FunctionRealS
import Theorem.Analysis.Section_11_9.Part3
import Abbrev.Chapter11.FunctionRealS
open Chapter9 Chapter10 Chapter11.BoundedInterval
open Chapter11
open Chapter11.DifferentiableOn


/--
[DifferentiableOn.of_F_11_9_2](https://github.com/teorth/analysis/blob/main/Analysis/Section_11_9.lean)
-/
@[path]
private lemma main
  {x:ℝ}
-- given
  (hx: ¬ ∃ r:ℚ, x = r)
  (hx': x ∈ Set.Icc 0 1) :
-- imply
  DifferentiableWithinAt ℝ F_11_9_2 (.Icc 0 1) x :=
-- proof
  Chapter11.DifferentiableOn.of_F_11_9_2 hx hx'


-- created on 2026-10-22
