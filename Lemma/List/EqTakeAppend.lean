module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
-- given
  (a b : List α) :
-- imply
  (a ++ b).take a.length = a := by
-- proof
  aesop


-- created on 2025-05-11
-- updated on 2026-11-29
