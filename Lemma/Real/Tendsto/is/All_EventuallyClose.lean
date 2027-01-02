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
[Sequence.tendsTo_def](https://github.com/teorth/analysis/blob/main/Analysis/Section_6_1.lean)
-/
@[path]
private lemma main
  {a:Sequence}
  {L:ℝ} :
-- imply
  a.TendsTo L ↔ ∀ ε > (0:ℝ), ε.EventuallyClose a L :=
-- proof
  Chapter6.Sequence.tendsTo_def a L

-- created on 2026-10-22
