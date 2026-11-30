module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Nat.Le.of.Lt
public import Lemma.Nat.Sub.eq.Zero.of.Le
open Nat
public section


@[path]
private lemma main
-- given
  (h : a < b) :
-- imply
  a - b = 0 := by
-- proof
  have h := Le.of.Lt h
  apply Sub.eq.Zero.of.Le h


-- created on 2025-05-14
-- updated on 2026-11-29
