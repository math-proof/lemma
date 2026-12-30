import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Appendix_B_1.Part6
open AppendixB AppendixB.PosintDecimal


/--
[PosintDecimal.eq_append](https://github.com/teorth/analysis/blob/main/Analysis/Appendix_B_1.lean)
-/
@[path]
private lemma main
  {p:PosintDecimal}
-- given
  (h: p.digits.length ≥ 2) :
-- imply
  ∃ (q:PosintDecimal) (d:Digit), p = q.append d :=
-- proof
  AppendixB.PosintDecimal.eq_append h


-- created on 2026-10-22
-- updated on 2026-12-30
