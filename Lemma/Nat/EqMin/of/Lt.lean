module
public import Theorem.Nat.Le.of.Lt
public import Lemma.Nat.EqMin.of.Le
public import Initialize.Tactic.Attr.Basic
open Nat
public section


@[path]
private lemma main
  [LinearOrder α]
  {a b : α}
-- given
  (h : a < b) :
-- imply
  a ⊓ b = a :=
-- proof
  EqMin.of.Le (Le.of.Lt h)


-- created on 2018-08-31
-- updated on 2026-11-29
