import Lemma.Int.EqNegNeg
import Lemma.Int.Gt.LtNegS
open Int


@[path]
private lemma main
  [AddGroup α]
  [LT α]
  [AddLeftStrictMono α]
  [AddRightStrictMono α]
  {x y : α}
-- given
  (h : -x < y) :
-- imply
  x > -y := by
-- proof
  apply Gt.LtNegS
  rwa [EqNegNeg]


-- created on 2025-03-20
-- updated on 2026-12-31
