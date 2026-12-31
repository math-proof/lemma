import Lemma.Int.Gt.LtNegS
import Lemma.Int.EqNegNeg
open Int


@[path]
private lemma main
  [AddGroup α]
  [LT α]
  [AddLeftStrictMono α]
  [AddRightStrictMono α]
  {x y : α}
-- given
  (h : x < y) :
-- imply
  -x > -y := by
-- proof
  apply Gt.LtNegS
  repeat rw [EqNegNeg]
  assumption


-- created on 2025-03-29
-- updated on 2026-12-31
