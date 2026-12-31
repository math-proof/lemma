import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Appendix_B_1.Part2
open AppendixB AppendixB.Digit


/--
[Digit.mk_eq_iff](https://github.com/teorth/analysis/blob/main/Analysis/Appendix_B_1.lean)
-/
@[path]
private lemma main
  {d:Digit}
  {n:ℕ}
-- given
  (h: n < 10) :
-- imply
  d = mk h ↔ (d:ℕ) = n :=
-- proof
  AppendixB.Digit.mk_eq_iff d h


-- created on 2026-10-22
-- updated on 2026-12-31
