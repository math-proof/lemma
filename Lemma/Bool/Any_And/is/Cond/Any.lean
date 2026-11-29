import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Bool.Any_And.is.Cond.Any)
- [comm](?lemma=Bool.Any_And.is.Cond.Any)
- [mp](?lemma=Bool.Any_And.is.Cond.Any)
- [mpr](?lemma=Bool.Any_And.is.Cond.Any)
-/
@[path, comm, mp, mpr]
private lemma main
  {p : α → Prop}
  {r : Prop} :
-- imply
  (∃ x : α, p x ∧ r) ↔ r ∧ ∃ x : α, p x := by
-- proof
  grind


-- created on 2018-08-24
-- updated on 2026-10-26
