module
public import Initialize.Tactic.Attr.Basic
open Nat


@[path]
private lemma main
  [Preorder α]
  {x y : α}
-- given
  (h : x > y) :
-- imply
  x ≥ y :=
-- proof
  le_of_lt h


-- created on 2018-06-28
-- updated on 2026-12-06
