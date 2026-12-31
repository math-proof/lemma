import Lemma.Int.EqNegNeg
import Lemma.Int.Ge.LeNegS
open Int


@[path]
private lemma main
  [AddGroup α]
  [LE α]
  [AddLeftMono α]
  [AddRightMono α]
  {a : α}
-- given
  (h : a ≤ -b) :
-- imply
  -a ≥ b := by
-- proof
  apply Ge.LeNegS
  rwa [EqNegNeg]


-- created on 2025-03-29
-- updated on 2026-12-31
