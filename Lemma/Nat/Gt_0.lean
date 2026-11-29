module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
-- given
  (i : Fin n) :
-- imply
  n > 0 := by
-- proof
  linarith [i.isLt]


-- created on 2025-06-07
-- updated on 2026-11-29
