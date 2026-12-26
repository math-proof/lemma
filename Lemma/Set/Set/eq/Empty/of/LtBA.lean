import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Section_11_1.Part12
import Theorem.Analysis.Section_11_1
import Instance.DecidableEq.BoundedInterval
import Theorem.Analysis.Section_11_1.Part2
import Instance.Inter.BoundedInterval
import Instance.Analysis.Section_11_1
import Instance.Membership.Real.BoundedInterval
import Structure.Analysis.Section_11_1
import Instance.Membership.BoundedInterval.PartitionI
import Instance.Bot.PartitionI
import Theorem.Analysis.Section_11_1.Part6
import Theorem.Analysis.Section_11_1.Part7
import Instance.LE.PartitionI
import Instance.Max.PartitionI
open Chapter11.BoundedInterval
open Chapter11


/--
[BoundedInterval.empty_of_lt](https://github.com/teorth/analysis/blob/main/Analysis/Section_11_1.lean)
-/
@[path]
private lemma main
  {I: BoundedInterval}
-- given
  (h: I.b < I.a) :
-- imply
  (I:Set ℝ) = ∅ :=
-- proof
  Chapter11.BoundedInterval.empty_of_lt h


-- created on 2026-10-22
