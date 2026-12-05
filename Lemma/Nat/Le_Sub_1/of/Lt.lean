module
public import Instance.Data.Int.Integers
public import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Nat.Le_Sub_1.of.Lt)
- [comm 1](?lemma=Nat.GeSub_1.of.Gt)
-/
@[path, comm 1]
private lemma main
  [IntegerRing Z]
  {a b : Z}
-- given
  (h : a < b) :
-- imply
  a ≤ b - 1 :=
-- proof
  IntegerRing.le_pred_of_lt h


-- created on 2018-05-05
-- updated on 2026-12-05
