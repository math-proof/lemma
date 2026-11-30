module
public import Initialize.Tactic.Attr.Basic
public section


@[path, comm]
private lemma main
-- given
  (p : α → Prop) :
-- imply
  (∃ x : α, p x) ↔ ¬∀ x : α, ¬p x := by
-- proof
  grind


-- created on 2024-07-01
-- updated on 2026-11-29
