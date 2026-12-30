module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
  {a b a' b' : List α}
-- given
  (h : a = b)
  (h' : a' = b') :
-- imply
  a ++ a' = b ++ b' := by
-- proof
  rw [h, h']


-- created on 2025-06-17
-- updated on 2026-11-29
