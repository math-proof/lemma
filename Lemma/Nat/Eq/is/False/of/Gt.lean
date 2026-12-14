import Lemma.Nat.Ne.of.Gt
import Lemma.Bool.Eq.is.False.Ne
open Bool Nat


@[path]
private lemma main
  [Preorder α]
  {a b : α}
-- given
  (h : a > b) :
-- imply
  a = b ↔ False := by
-- proof
  have := Ne.of.Gt h
  apply Eq.is.False.Ne this


-- created on 2025-03-29
-- updated on 2026-12-14
