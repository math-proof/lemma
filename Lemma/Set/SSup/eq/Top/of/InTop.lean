import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Section_5_5.Part5
import Theorem.Analysis.Section_5_epilogue.Part5
import Theorem.Analysis.Section_6_2.Part2
import Abbrev.SetEReal
import Abbrev.ExtendedReal.EReal
open EReal


/--
[EReal.sup_of_infty_mem](https://github.com/teorth/analysis/blob/main/Analysis/Section_6_2.lean)
-/
@[path]
private lemma main
  {E: Set EReal}
-- given
  (hE: ⊤ ∈ E) :
-- imply
  sSup E = ⊤ :=
-- proof
  EReal.sup_of_infty_mem hE


-- created on 2026-10-22
