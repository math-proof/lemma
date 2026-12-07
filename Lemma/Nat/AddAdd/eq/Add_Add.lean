module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Nat.Add
open Nat


/--
attribute generated:
- [path](?lemma=Nat.AddAdd.eq.Add_Add)
- [comm](?lemma=Nat.Add_Add.eq.AddAdd)
-/
@[path, comm]
private lemma main
  [AddSemigroup α]
-- given
  (a b c : α) :
-- imply
  a + b + c = a + (b + c) :=
-- proof
  add_assoc a b c

/--
attribute generated:
- [path](?lemma=Nat.AddAdd.eq.Add_Add.comm)
- [comm](?lemma=Nat.Add_Add.eq.AddAdd.comm)
-/
@[path, comm]
private lemma Comm
  [AddCommSemigroup α]
-- given
  (a b c : α) :
-- imply
  a + b + c = a + (c + b) :=
-- proof
  (add_assoc a b c).trans (congrArg (a + ·) (add_comm b c))


-- created on 2024-07-01
-- updated on 2026-12-07
