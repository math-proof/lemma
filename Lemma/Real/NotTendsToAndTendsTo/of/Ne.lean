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
[Sequence.tendsTo_unique](https://github.com/teorth/analysis/blob/main/Analysis/Section_6_1.lean)
-/
@[path]
private lemma main
  {a:Sequence}
  {L L':ℝ}
-- given
  (h:L ≠ L') :
-- imply
  ¬ (a.TendsTo L ∧ a.TendsTo L') :=
-- proof
  Chapter6.Sequence.tendsTo_unique a h


-- created on 2026-10-22
