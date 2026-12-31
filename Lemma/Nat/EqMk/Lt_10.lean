import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Appendix_B_1.Part2
open AppendixB AppendixB.Digit


/--
[Digit.toNat_mk](https://github.com/teorth/analysis/blob/main/Analysis/Appendix_B_1.lean)
-/
@[path]
private lemma main
  {n:ℕ}
-- given
  (h: n < 10) :
-- imply
  (Digit.mk h:ℕ) = n :=
-- proof
  AppendixB.Digit.toNat_mk h


-- created on 2026-10-22
-- updated on 2027-01-01
