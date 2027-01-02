import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Section_5_1.Part9
import Theorem.Analysis.Section_5_3.Part12
import Theorem.Analysis.Section_5_epilogue.Part5
import Theorem.Analysis.Section_6_1.Part24
import Abbrev.Sequence.Prop.FunctionNatRat.FunctionNatRat
open Real
open Real.CloseSeq


/--
[Real.CloseSeq.mono](https://github.com/teorth/analysis/blob/main/Analysis/Section_6_1.lean)
-/
@[path]
private lemma main
  {a: Chapter6.Sequence}
  {ε₁ ε₂ L: ℝ}
-- given
  (hε: ε₁ ≤ ε₂)
  (hclose: ε₁.CloseSeq a L) :
-- imply
  ε₂.CloseSeq a L :=
-- proof
  Real.CloseSeq.mono hε hclose


-- created on 2026-10-22
