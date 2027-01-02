import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Section_5_1.Part9
import Theorem.Analysis.Section_5_3.Part12
import Theorem.Analysis.Section_5_epilogue.Part5
import Theorem.Analysis.Section_6_1.Part24
import Abbrev.Sequence.Prop.FunctionNatRat.FunctionNatRat
open Chapter6
open Chapter6.Sequence


/--
[Sequence.isCauchy_of_rat](https://github.com/teorth/analysis/blob/main/Analysis/Section_6_1.lean)
-/
@[path]
private lemma main
  {a: Chapter5.Sequence} :
-- imply
  a.IsCauchy ↔ (a:Sequence).IsCauchy :=
-- proof
  Chapter6.Sequence.isCauchy_of_rat a


-- created on 2026-10-22
