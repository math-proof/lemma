import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Bool.Imp_Ite.is.Imp)
- [comm](?lemma=Bool.Imp.is.Imp_Ite)
- [mp](?lemma=Bool.Imp.of.Imp_Ite)
- [mpr](?lemma=Bool.Imp_Ite.of.Imp)
-/
@[path, comm, mp, mpr]
private lemma main
  [Decidable p]
  {α : Type*}
  {a b c : α} :
-- imply
  (p → (if p then a else b) = c) ↔ (p → a = c) := by
-- proof
  grind


-- created on 2019-10-05
-- updated on 2026-10-26
