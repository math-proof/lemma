module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Nat.LeAdd_1.of.Lt
public import Lemma.Nat.NotLe.is.Gt
public import Theorem.Nat.LtAddS.is.Lt
public import Lemma.Nat.Gt.of.Gt.Ge
public import Lemma.Nat.NotGt
open Nat
public section


@[path, comm 1]
private lemma main
  [IntegerRing Z]
  {x y : Z}
-- given
  (h : x < y + 1) :
-- imply
  x ≤ y := by
-- proof
  have h_Le := LeAdd_1.of.Lt h
  by_contra h'
  have := Gt.of.NotLe h'
  have : x + 1 > y + 1 := GtAddS.of.Gt this (a := 1)
  have := Gt.of.Gt.Ge this h_Le
  have := NotGt (a := x + 1)
  contradiction


-- created on 2025-03-29
-- updated on 2026-11-29
