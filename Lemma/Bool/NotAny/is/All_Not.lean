import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Bool.NotAny.is.All_Not)
- [comm](?lemma=Bool.NotAny.is.All_Not)
- [mp](?lemma=Bool.NotAny.is.All_Not)
- [mpr](?lemma=Bool.NotAny.is.All_Not)
-/
@[path, comm, mp, mpr]
private lemma main
-- given
  (p : α → Prop) :
-- imply
  (¬∃ x : α, p x) ↔ ∀ x : α, ¬p x := by
-- proof
  grind


-- created on 2024-07-01
-- updated on 2026-10-26
