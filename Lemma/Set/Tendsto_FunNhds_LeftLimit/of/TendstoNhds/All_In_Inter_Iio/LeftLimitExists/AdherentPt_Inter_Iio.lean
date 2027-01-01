import Mathlib
import Initialize.Tactic.Attr.Basic
import Mathlib.Data.Real.Sign
import Theorem.Analysis.Section_9_1.Part3
import Theorem.Analysis.Section_9_3
import Theorem.Analysis.Section_9_4.Part2
import Theorem.Analysis.Section_9_5
import Abbrev.Chapter9.Prop.Real.FunctionRealS.SetReal
open Chapter9
open Chapter9.left_limit


/--
[left_limit.conv](https://github.com/teorth/analysis/blob/main/Analysis/Section_9_5.lean)
-/
@[path]
private lemma main
  {X: Set ℝ}
  {f: ℝ → ℝ}
  {x₀:ℝ}
  {a:ℕ → ℝ}
-- given
  (had: AdherentPt x₀ (X ∩ .Iio x₀))
  (h: LeftLimitExists X f x₀)
  (ha: ∀ n, a n ∈ X ∩ .Iio x₀)
  (hconv: Filter.atTop.Tendsto a (nhds x₀)) :
-- imply
  Filter.atTop.Tendsto (fun n ↦ f (a n)) (nhds (left_limit X f x₀)) :=
-- proof
  Chapter9.left_limit.conv had h a ha hconv


-- created on 2026-10-22
