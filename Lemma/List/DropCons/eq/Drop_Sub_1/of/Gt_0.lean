module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
  {i : ℕ}
-- given
  (h : i > 0)
  (a : α)
  (l : List α) :
-- imply
  (a :: l).drop i = l.drop (i - 1) := by
-- proof
  apply List.drop_cons h


-- created on 2025-10-03
-- updated on 2026-11-29
