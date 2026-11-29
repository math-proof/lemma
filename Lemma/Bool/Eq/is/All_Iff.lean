import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Bool.Eq.is.All_Iff)
- [comm](?lemma=Bool.Eq.is.All_Iff)
- [mp](?lemma=Bool.Eq.is.All_Iff)
- [mpr](?lemma=Bool.Eq.is.All_Iff)
-/
@[path, comm, mp, mpr]
private lemma main
-- given
  (f g : α → Prop) :
-- imply
  f = g ↔ ∀ x, f x ↔ g x := by
-- proof
  grind


-- created on 2025-07-16
