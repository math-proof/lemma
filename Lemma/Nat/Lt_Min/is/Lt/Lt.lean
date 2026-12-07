import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Nat.Lt_Min.is.Lt.Lt)
- [comm](?lemma=Nat.Lt.Lt.is.Lt_Min)
- [mp](?lemma=Nat.Lt.Lt.of.Lt_Min)
- [mpr](?lemma=Nat.Lt_Min.of.Lt.Lt)
-/
@[path, comm, mp, mpr]
private lemma main
  [LinearOrder α]
-- given
  (x a b : α) :
-- imply
  x < a ⊓ b ↔ x < a ∧ x < b := by
-- proof
  constructor <;>
  ·
    intros
    simp_all


-- created on 2025-09-29
