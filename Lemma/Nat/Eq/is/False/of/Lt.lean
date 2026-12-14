import Lemma.Nat.Ne.of.Lt
import Lemma.Bool.Eq.is.False.Ne
open Bool Nat


@[path]
private lemma main
  [LinearOrder α]
  {a b : α}
-- given
  (h : a < b) :
-- imply
  a = b ↔ False := by
-- proof
  have := Ne.of.Lt h
  apply Eq.is.False.Ne this


-- created on 2025-03-27
-- updated on 2026-12-14
