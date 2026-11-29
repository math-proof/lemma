import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Bool.BFnIte.is.Imp.Imp)
- [comm](?lemma=Bool.BFnIte.is.Imp.Imp)
- [mp](?lemma=Bool.BFnIte.is.Imp.Imp)
- [mpr](?lemma=Bool.BFnIte.is.Imp.Imp)
-/
@[path, comm, mp, mpr]
private lemma main
  [Decidable p]
  {R : β → α → Prop}
  {x : α}
  {a b : β} :
-- imply
  R (if p then
    a
  else
    b) x ↔ (p → R a x) ∧ (¬p → R b x) := by
-- proof
  grind


-- created on 2025-08-12
-- updated on 2026-10-26
