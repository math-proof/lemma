import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Section_5_5.Part5
import Theorem.Analysis.Section_5_epilogue.Part5
import Theorem.Analysis.Section_6_2.Part2
import Abbrev.SetEReal
import Abbrev.ExtendedReal.EReal
open EReal


/--
[EReal.neg_of_real](https://github.com/teorth/analysis/blob/main/Analysis/Section_6_2.lean)
-/
@[path]
private lemma main
  {x:Real} :
-- imply
  -(x:EReal) = (-x:ℝ) :=
-- proof
  EReal.neg_of_real x


-- created on 2026-10-22
