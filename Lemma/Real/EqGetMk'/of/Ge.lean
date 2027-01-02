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
[Sequence.eval_mk](https://github.com/teorth/analysis/blob/main/Analysis/Section_6_1.lean)
-/
@[path]
private lemma main
  {n m:ℤ}
  {a: { n // n ≥ m } → ℝ}
-- given
  (h: n ≥ m) :
-- imply
  (Sequence.mk' m a) n = a ⟨ n, h ⟩ :=
-- proof
  Chapter6.Sequence.eval_mk a h


-- created on 2026-10-22
