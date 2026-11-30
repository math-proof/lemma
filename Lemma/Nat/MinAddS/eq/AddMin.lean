module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Nat.EqMin.of.Le
public import Lemma.Nat.LeAddS.is.Le
public import Lemma.Nat.EqMin.of.Gt
public import Theorem.Nat.LtAddS.is.Lt
open Nat
public section


@[path]
private lemma main
  [LinearOrder α]
  [Add α]
  [AddLeftMono α] [AddRightMono α]
  [AddLeftStrictMono α] [AddRightStrictMono α]
-- given
  (a b c: α) :
-- imply
  (a + c) ⊓ (b + c) = a ⊓ b + c := by
-- proof
  if h : a ≤ b then
    rw [EqMin.of.Le h]
    have h' := LeAddS.of.Le (a := c) h
    rw [EqMin.of.Le h']
  else
    simp at h
    rw [EqMin.of.Gt h]
    have h' := GtAddS.of.Gt (a := c) h
    rw [EqMin.of.Gt h']


-- created on 2025-06-18
-- updated on 2026-11-29
