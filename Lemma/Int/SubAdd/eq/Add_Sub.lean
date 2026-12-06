module
public import Theorem.Nat.Add
public import Initialize.Tactic.Attr.Basic
open Nat


/--
attribute generated:
- [path](?lemma=Int.SubAdd.eq.Add_Sub)
- [comm](?lemma=Int.Add_Sub.eq.SubAdd)
-/
@[path, comm]
private lemma main
  [SubNegMonoid α]
-- given
  (a b c : α) :
-- imply
  a + b - c = a + (b - c) :=
-- proof
  add_sub_assoc a b c

@[path, comm]
private lemma Comm
  [AddCommGroup α]
-- given
  (a b c : α) :
-- imply
  a + b - c = b + (a - c) := by
-- proof
  rw [Add.comm]
  rw [main]


-- created on 2024-07-01
-- updated on 2026-12-06
