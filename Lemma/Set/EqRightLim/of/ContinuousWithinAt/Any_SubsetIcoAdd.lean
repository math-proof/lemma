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
[right_lim_of_continuous](https://github.com/teorth/analysis/blob/main/Analysis/Section_11_8.lean)
-/
@[path]
private lemma main
  {X:Set ℝ}
  {f: ℝ → ℝ}
  {x₀:ℝ}
-- given
  (h : ∃ ε>0, .Ico x₀ (x₀+ε) ⊆ X)
  (hf: ContinuousWithinAt f X x₀) :
-- imply
  right_lim f x₀ = f x₀ :=
-- proof
  Chapter11.right_lim_of_continuous h hf


-- created on 2026-10-22
