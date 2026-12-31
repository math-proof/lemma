import Lemma.Nat.Le.of.Lt
import Lemma.Bool.Iff_True
open Bool Nat


@[path]
private lemma main
  [Preorder α]
  {a b : α}
-- given
  (h : a < b) :
-- imply
  a ≤ b ↔ True := by
-- proof
  have := Le.of.Lt h
  apply Iff_True this


-- created on 2025-03-29
