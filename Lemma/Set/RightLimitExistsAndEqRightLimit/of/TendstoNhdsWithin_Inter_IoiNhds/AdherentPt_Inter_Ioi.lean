import Mathlib
import Initialize.Tactic.Attr.Basic
import Mathlib.Data.Real.Sign
import Theorem.Analysis.Section_9_1.Part3
import Theorem.Analysis.Section_9_3
import Theorem.Analysis.Section_9_4.Part2
import Theorem.Analysis.Section_9_5
import Abbrev.Chapter9.Prop.Real.FunctionRealS.SetReal
open Chapter9
open Chapter9.right_limit


/--
[right_limit.eq](https://github.com/teorth/analysis/blob/main/Analysis/Section_9_5.lean)
-/
@[path]
private lemma main
  {X: Set ℝ}
  {f: ℝ → ℝ}
  {x₀ L : ℝ}
-- given
  (had: AdherentPt x₀ (X ∩ .Ioi x₀))
  (h: (nhdsWithin x₀ (X ∩ .Ioi x₀)).Tendsto f (nhds L)) :
-- imply
  RightLimitExists X f x₀ ∧ right_limit X f x₀ = L :=
-- proof
  Chapter9.right_limit.eq had h


-- created on 2026-10-22
