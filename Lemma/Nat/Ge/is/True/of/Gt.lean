import Lemma.Bool.Iff_True
import Lemma.Nat.Ge.of.Gt
open Bool Nat


@[path]
private lemma main
  [Preorder α]
  {a b : α}
-- given
  (h : a > b) :
-- imply
  a ≥ b ↔ True := by
-- proof
  have := Ge.of.Gt h
  apply Iff_True this


-- created on 2025-03-29
