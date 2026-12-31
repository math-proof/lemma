import Mathlib
import Initialize.Tactic.Attr.Basic
import Mathlib.Topology.Instances.Irrational
import Theorem.Analysis.Section_11_6
import Theorem.Analysis.Section_11_8.Part6
import Abbrev.Chapter11.Real.FunctionRealS.BoundedInterval.FunctionRealS
import Abbrev.Chapter11.Prop.FunctionRealS.BoundedInterval.FunctionRealS
open Chapter11.BoundedInterval Chapter9
open Chapter11


/--
[BoundedInterval.join_Ico_Icc'](https://github.com/teorth/analysis/blob/main/Analysis/Section_11_8.lean)
-/
@[path]
private lemma main
  {a b c:ℝ}
-- given
  (hab: a ≤ b)
  (hbc: b ≤ c) :
-- imply
  (Icc a c).joins' (Ico a b) (Icc b c) :=
-- proof
  Chapter11.BoundedInterval.join_Ico_Icc' hab hbc


-- created on 2026-10-22
