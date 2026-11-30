module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Rat.EqMulDiv.of.Ne_0
public import Lemma.Nat.Ne.of.Gt
open Nat Rat
public section


@[path]
private lemma main
  [Field α] [LinearOrder α] [IsStrictOrderedRing α]
  {b : α}
-- given
  (h : b > 0)
  (a : α) :
-- imply
  a / b * b = a := by
-- proof
  apply EqMulDiv.of.Ne_0 (Ne.of.Gt h)


-- created on 2025-05-04
-- updated on 2026-11-30
