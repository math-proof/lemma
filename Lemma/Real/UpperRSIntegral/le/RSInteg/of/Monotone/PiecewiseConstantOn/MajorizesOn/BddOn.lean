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
[upper_RS_integral_le_integ](https://github.com/teorth/analysis/blob/main/Analysis/Section_11_8.lean)
-/
@[path]
private lemma main
  {f g:ℝ → ℝ}
  {I : Chapter11.BoundedInterval}
  {α:ℝ → ℝ}
-- given
  (hf: BddOn f I)
  (hfg: MajorizesOn g f I)
  (hg: PiecewiseConstantOn g I)
  (hα: Monotone α) :
-- imply
  upper_RS_integral f I α ≤ PiecewiseConstantOn.RS_integ g I α :=
-- proof
  Chapter11.upper_RS_integral_le_integ hf hfg hg hα


-- created on 2026-10-22
-- updated on 2026-12-31
