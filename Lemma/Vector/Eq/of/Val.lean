import Initialize.Tactic.Attr.Basic
import Mathlib.Data.Vector.Basic
import Lemma.Nat.Eq.Eq.UFn
open Bool Nat


@[path]
private lemma main
  {a b : List.Vector α n}
-- given
  (h : a.val = b.val) :
-- imply
  a = b :=
-- proof
  List.Vector.eq a b h

@[path]
private lemma Fun
  {a b : Fin n → α}
-- given
  (h : List.ofFn a = List.ofFn b) :
-- imply
  a = b :=
-- proof
  List.ofFn_inj.mp h

@[path]
private lemma nat
  {a : List.Vector α n}
  {b : List.Vector α n'}
-- given
  (h : a.val = b.val) :
-- imply
  n = n' := by
-- proof
  have := Eq.Eq.UFn h List.length
  simp at this
  assumption

@[path]
private lemma Fun_nat
  {a : Fin n → α}
  {b : Fin n' → α}
-- given
  (h : List.ofFn a = List.ofFn b) :
-- imply
  n = n' := by
-- proof
  have := Eq.Eq.UFn h List.length
  simp at this
  assumption


-- created on 2025-10-03
-- updated on 2026-12-15
