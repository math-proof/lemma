module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
-- given
  (s : List α)
  (i : ℕ) :
-- imply
  s.take i ++ s.drop i = s := by
-- proof
  apply List.take_append_drop


-- created on 2025-05-09
-- updated on 2026-11-29
