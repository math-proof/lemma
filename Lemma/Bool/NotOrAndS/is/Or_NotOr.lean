import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Bool.NotOrAndS.is.Or_NotOr)
- [comm](?lemma=Bool.NotOrAndS.is.Or_NotOr)
-/
@[path, comm]
private lemma main
-- given
  (p q : Prop) :
-- imply
  ¬((¬p ∧ q) ∨ (p ∧ ¬q)) ↔ (p ∧ q) ∨ ¬(p ∨ q) := by
-- proof
  grind


-- created on 2026-07-26
