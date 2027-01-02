import Initialize.Tactic.Attr.Basic
import Mathlib
import Mathlib.Algebra.Group.MinimalAxioms
import Theorem.Analysis.Section_5_2.Part2
import Theorem.Analysis.Section_5_3.Part3
import Theorem.Analysis.Section_5_1.Part5
import Abbrev.Chapter5.Real.FunctionNatRat
open Chapter5 hiding Real
open Chapter5.CauchySequence


/--
[CauchySequence.ext'](https://github.com/teorth/analysis/blob/main/Analysis/Section_5_3.lean)
-/
@[path]
private lemma main
  {a b: CauchySequence}
-- given
  (h: a.seq = b.seq) :
-- imply
  a = b :=
-- proof
  Chapter5.CauchySequence.ext' h


-- created on 2026-10-22
