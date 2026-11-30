module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
  {s : List α}
-- given
  (h : s.length > i) :
-- imply
  s.drop i = s[i] :: s.drop (i + 1) := by
-- proof
  apply List.drop_eq_getElem_cons h


-- created on 2025-06-14
-- updated on 2026-11-29
