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
open Chapter11.Partition


/--
[Partition.intervals_of_add_empty](https://github.com/teorth/analysis/blob/main/Analysis/Section_11_1.lean)
-/
@[path]
private lemma main
  {I: Chapter11.BoundedInterval}
  {P: Partition I} :
-- imply
  (P.add_empty).intervals = P.intervals ∪ {∅} :=
-- proof
  Chapter11.Partition.intervals_of_add_empty I P


-- created on 2026-10-22
