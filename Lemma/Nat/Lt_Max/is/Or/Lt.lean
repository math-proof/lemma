import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Nat.Lt_Max.is.Or.Lt)
- [mp](?lemma=Nat.Lt_Max.is.Or.Lt)
- [mpr](?lemma=Nat.Lt_Max.is.Or.Lt)
-/
@[path, mp, mpr]
private lemma main
  [LinearOrder α]
  {x y z : α} :
-- imply
  x < max y z ↔ x < y ∨ x < z :=
-- proof
  lt_max_iff


-- created on 2026-10-07
