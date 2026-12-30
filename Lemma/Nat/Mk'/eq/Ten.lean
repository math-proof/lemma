import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Appendix_B_1.Part8
import Abbrev.PosintDecimal.Nat.Nat.PosintDecimal
open AppendixB
open AppendixB.PosintDecimal


/--
[PosintDecimal.ten_eq_ten](https://github.com/teorth/analysis/blob/main/Analysis/Appendix_B_1.lean)
-/
@[path]
private lemma main
  :
-- imply
  (mk' 1 [0] (by decide):ℕ) = 10 :=
-- proof
  AppendixB.PosintDecimal.ten_eq_ten


-- created on 2026-10-22
