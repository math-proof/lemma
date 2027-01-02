import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Section_5_5.Part5
import Theorem.Analysis.Section_5_epilogue.Part5
import Theorem.Analysis.Section_6_2.Part2
import Abbrev.SetEReal
import Abbrev.ExtendedReal.EReal
open EReal


/--
[EReal.inf_eq_neg_sup](https://github.com/teorth/analysis/blob/main/Analysis/Section_6_2.lean)
-/
@[path]
private lemma main
  {E: Set EReal} :
-- imply
  sInf E = - sSup (-E) :=
-- proof
  EReal.inf_eq_neg_sup E


-- created on 2026-10-22
