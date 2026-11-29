import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Bool.BFn_Ite.is.Imp.Imp)
- [comm](?lemma=Bool.BFn_Ite.is.Imp.Imp)
- [mp](?lemma=Bool.BFn_Ite.is.Imp.Imp)
- [mpr](?lemma=Bool.BFn_Ite.is.Imp.Imp)
-/
@[path, comm, mp, mpr]
private lemma main
  [Decidable p]
  {R : α → β → Prop}
  {x : α}
  {a b : β} :
-- imply
  R x (if p then
    a
  else
    b) ↔ (p → R x a) ∧ (¬p → R x b) := by
-- proof
  grind


-- created on 2025-01-12
-- updated on 2026-10-26
