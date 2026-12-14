import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {p q : Prop}
-- given
  (h : p → q) :
-- imply
  p ∨ q ↔ q := by
-- proof
  have := h
  tauto


-- created on 2026-08-06
