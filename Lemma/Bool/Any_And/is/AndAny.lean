import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Bool.Any_And.is.AndAny)
- [comm](?lemma=Bool.Any_And.is.AndAny)
- [mp](?lemma=Bool.Any_And.is.AndAny)
- [mpr](?lemma=Bool.Any_And.is.AndAny)
-/
@[path, comm, mp, mpr]
private lemma main
  {r : Prop}
  {p : α → Prop} :
-- imply
  (∃ x : α, p x ∧ r) ↔ (∃ x : α, p x) ∧ r := by
-- proof
  grind


-- created on 2024-07-01
-- updated on 2026-10-26
