import Lemma.Int.EqNegNeg
import Lemma.Int.Le.GeNegS
open Int


@[path]
private lemma main
  [AddGroup α]
  [LE α]
  [AddLeftMono α]
  [AddRightMono α]
  {a : α}
-- given
  (h : a ≥ -b) :
-- imply
  -a ≤ b := by
-- proof
  apply Le.GeNegS
  rwa [EqNegNeg]


-- created on 2025-03-29
