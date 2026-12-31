import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Section_8_1.Part3
open Chapter8 Chapter8.CountablyInfinite


/--
[CountablyInfinite.equiv](https://github.com/teorth/analysis/blob/main/Analysis/Section_8_1.lean)
-/
@[path]
private lemma main
  {X Y: Type}
-- given
  (h₀ : EqualCard X Y) :
-- imply
  CountablyInfinite X ↔ CountablyInfinite Y :=
-- proof
  Chapter8.CountablyInfinite.equiv h₀


-- created on 2026-10-22
-- updated on 2027-01-01
