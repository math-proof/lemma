import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Section_9_2
import Abbrev.Chapter9.FunctionRealS
open Chapter9


/--
[max_func_eval](https://github.com/teorth/analysis/blob/main/Analysis/Section_9_2.lean)
-/
@[path]
private lemma main
  {f g: ℝ → ℝ}
  {x: ℝ} :
-- imply
  max f g x = max (f x) (g x) :=
-- proof
  Chapter9.max_func_eval f g x


-- created on 2026-10-20
