module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Nat.Ne.of.Lt
open Nat
public section


@[path]
private lemma main
  [Preorder α]
  {x y : α}
-- given
  (h : x > y) :
-- imply
  x ≠ y := by
-- proof
  apply (Ne.of.Lt h).symm


-- created on 2021-09-06
-- updated on 2026-11-29
