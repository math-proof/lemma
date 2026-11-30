module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
  {a b : α}
-- given
  (h : a = b) :
-- imply
  a = x ↔ b = x := by
-- proof
  rw [h]


public theorem Bool.IffEqS.of.Eq.left
  {a b : α}
-- given
  (h : a = b) :
-- imply
  x = a ↔ x = b := by
-- proof
  rw [h]


-- created on 2025-05-29
-- updated on 2026-11-29
