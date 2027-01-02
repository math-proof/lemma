import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Section_5_1.Part9
import Theorem.Analysis.Section_5_3.Part12
import Theorem.Analysis.Section_5_epilogue.Part5
import Theorem.Analysis.Section_6_1.Part24
import Abbrev.Sequence.Prop.FunctionNatRat.FunctionNatRat
open Real


/--
[Real.eventuallyClose_def](https://github.com/teorth/analysis/blob/main/Analysis/Section_6_1.lean)
-/
@[path]
private lemma main
  {ε: ℝ}
  {a: Chapter6.Sequence}
  {L:ℝ} :
-- imply
  ε.EventuallyClose a L ↔ ∃ N, (N ≥ a.m) ∧ ε.CloseSeq (a.from N) L :=
-- proof
  Real.eventuallyClose_def ε a L


-- created on 2026-10-22
