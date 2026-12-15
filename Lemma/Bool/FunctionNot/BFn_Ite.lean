import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  [Decidable p]
  {R : α → β → Prop}
  {x : α}
  {a b : β}
-- given
  (h : R x (if p then
    a
  else
    b)) :
-- imply
  ¬p → R x b := by
-- proof
  intro hp
  simpa [hp] using h


-- created on 2025-01-12
-- updated on 2026-10-26
