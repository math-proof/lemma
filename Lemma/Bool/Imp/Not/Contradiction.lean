import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {p q : Prop}
-- given
  (h : ¬p) :
-- imply
  p → q := by
-- proof
  intro hp
  exact absurd hp h


-- created on 2024-07-01
