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


/--
[cts_of_integ](https://github.com/teorth/analysis/blob/main/Analysis/Section_11_9.lean)
-/
@[path]
private lemma main
  {a b:ℝ}
  {f:ℝ → ℝ}
-- given
  (hf: IntegrableOn f (Icc a b)) :
-- imply
  ContinuousOn (fun x => integ f (Icc a x)) (.Icc a b) :=
-- proof
  Chapter11.cts_of_integ hf


-- created on 2026-10-22
