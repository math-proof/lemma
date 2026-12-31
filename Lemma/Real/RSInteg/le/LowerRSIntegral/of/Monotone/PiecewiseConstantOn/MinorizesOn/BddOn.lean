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
[integ_le_lower_RS_integral](https://github.com/teorth/analysis/blob/main/Analysis/Section_11_8.lean)
-/
@[path]
private lemma main
  {f h:ℝ → ℝ}
  {I : Chapter11.BoundedInterval}
  {α:ℝ → ℝ}
-- given
  (hf: BddOn f I)
  (hfh: MinorizesOn h f I)
  (hg: PiecewiseConstantOn h I)
  (hα: Monotone α) :
-- imply
  PiecewiseConstantOn.RS_integ h I α ≤ lower_RS_integral f I α :=
-- proof
  Chapter11.integ_le_lower_RS_integral hf hfh hg hα


-- created on 2026-10-22
-- updated on 2026-12-31
