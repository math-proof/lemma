module
public import Class.Data.Int.Integers
public import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Nat.LeAdd_1.of.Lt)
- [comm 1](?lemma=Nat.Ge_Add_1.of.Gt)
-/
@[path, comm 1]
private lemma main
  [IntegerRing Z]
  {x y : Z}
-- given
  (h : x < y) :
-- imply
  x + 1 ≤ y :=
-- proof
  IntegerRing.succ_le_of_lt h


-- created on 2018-10-14
-- updated on 2026-12-05
