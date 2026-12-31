import Lemma.Int.EqNegNeg
import Lemma.Int.Ge.LeNegS
open Int


@[path]
private lemma main
  [AddGroup α]
  [LE α]
  [AddLeftMono α]
  [AddRightMono α]
  {x y : α}
-- given
  (h : x ≤ y) :
-- imply
  -x ≥ - y := by
-- proof
  apply Ge.LeNegS
  repeat rw [EqNegNeg]
  assumption


-- created on 2025-03-29
-- updated on 2026-12-31
