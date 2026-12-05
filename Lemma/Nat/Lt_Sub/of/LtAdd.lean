module
public import Theorem.Nat.Add
public import Initialize.Tactic.Attr.Basic
open Nat


/--
attribute generated:
- [path](?lemma=Nat.Lt_Sub.of.LtAdd)
- [comm 1](?lemma=Nat.GtSub.of.Gt_Add)
-/
@[path, comm 1]
private lemma main
  {a b c : ℕ}
-- given
  (h : a + b < c) :
-- imply
  a < c - b :=
-- proof
  Nat.lt_sub_of_add_lt h

@[path, comm 1]
private lemma left
  {a b c : ℕ}
-- given
  (h : a + b < c) :
-- imply
  b < c - a := by
-- proof
  rw [Add.comm] at h
  exact main h


-- created on 2025-10-10
-- updated on 2026-12-06
