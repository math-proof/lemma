module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Nat.Ne.of.Gt
public import Lemma.Rat.Div.eq.One.of.Ne_0
open Rat Nat
public section


@[path]
private lemma main
  [Preorder α]
  [GroupWithZero α]
  {x : α}
-- given
  (h : x > 0) :
-- imply
  x / x = 1 := by
-- proof
  apply (Div.eq.One.of.Ne_0 ∘ Ne.of.Gt) h


-- created on 2024-11-25
-- updated on 2026-11-29
