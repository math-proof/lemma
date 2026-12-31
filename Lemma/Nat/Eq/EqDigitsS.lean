import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Appendix_B_1.Part8
import Abbrev.PosintDecimal.Nat.Nat.PosintDecimal
open AppendixB AppendixB.PosintDecimal


/--
[PosintDecimal.congr'](https://github.com/teorth/analysis/blob/main/Analysis/Appendix_B_1.lean)
-/
@[path]
private lemma main
  {p q:PosintDecimal}
-- given
  (h: p.digits = q.digits) :
-- imply
  p = q :=
-- proof
  AppendixB.PosintDecimal.congr' h


-- created on 2026-10-22
-- updated on 2026-12-31
