import Lemma.Bool.False.AndNot
open Bool Nat


@[path]
private lemma main
-- given
  (h : p ∧ ¬p) :
-- imply
  False := by
-- proof
  rw [And.comm] at h
  apply False.AndNot h


-- created on 2024-07-01
-- updated on 2026-12-14
