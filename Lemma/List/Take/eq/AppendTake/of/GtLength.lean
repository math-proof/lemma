module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
  {s : List α}
-- given
  (h : s.length > i) :
-- imply
  s.take (i + 1) = s.take i ++ [s[i]] := by
-- proof
  apply List.take_succ_eq_append_getElem h


-- created on 2025-10-27
-- updated on 2026-11-29
