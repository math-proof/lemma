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
[BoundedInterval.dist_le_length](https://github.com/teorth/analysis/blob/main/Analysis/Section_11_1.lean)
-/
@[path]
private lemma main
  {I:BoundedInterval}
  {x y:ℝ}
-- given
  (hx: x ∈ I)
  (hy: y ∈ I) :
-- imply
  |x - y| ≤ |I|ₗ :=
-- proof
  Chapter11.BoundedInterval.dist_le_length hx hy


-- created on 2026-10-22
