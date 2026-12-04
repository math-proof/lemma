module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Nat.AddAdd.eq.Add_Add
open Nat


/--
attribute generated:
- [path](?lemma=Nat.AddAdd)
- [comm](?lemma=Nat.AddAdd.comm)
-/
@[path, comm]
private lemma main
  [AddCommSemigroup α]
-- given
  (a b c : α) :
-- imply
  a + b + c = a + c + b := by
-- proof
  repeat rw [Add.comm (b := c)]
  rw [← AddAdd.eq.Add_Add]

@[path, comm]
private lemma rotate
  [AddCommSemigroup α]
-- given
  (a b c : α) :
-- imply
  a + b + c = b + c + a := by
-- proof
  rw [AddAdd.eq.Add_Add]
  rw [Add.comm]

@[path, comm]
private lemma swap
  [AddCommSemigroup α]
-- given
  (a b c : α) :
-- imply
  a + b + c = b + a + c := by
-- proof
  grind


-- created on 2025-06-06
-- updated on 2026-12-04
