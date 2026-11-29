import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Bool.NotOr.is.Imp.Not)
- [comm](?lemma=Bool.NotOr.is.Imp.Not)
-/
@[path, comm]
private lemma main
-- given
  (p q : Prop) :
-- imply
  ¬(p ∨ q) ↔ (q → p) ∧ ¬p := by
-- proof
  grind


-- created on 2025-04-09
-- updated on 2026-10-26
