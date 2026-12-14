import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {p : Prop}
-- given
  (h : ¬p) :
-- imply
  p ↔ False := by
-- proof
  simp [h]


-- created on 2025-03-29
-- updated on 2026-12-14
