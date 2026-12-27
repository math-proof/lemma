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
[Partition.intervals_of_join](https://github.com/teorth/analysis/blob/main/Analysis/Section_11_1.lean)
-/
@[path]
private lemma main
  {I J K: Chapter11.BoundedInterval}
  {h:K.joins I J}
  {P: Partition I}
  {Q: Partition J} :
-- imply
  (P.join Q h).intervals = P.intervals ∪ Q.intervals :=
-- proof
  Chapter11.Partition.intervals_of_join P Q


-- created on 2026-10-22
