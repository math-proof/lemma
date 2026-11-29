module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
-- given
  (head : α)
  (tail : List α) :
-- imply
  head :: tail = [head] ++ tail := by
-- proof
  apply List.singleton_append.symm


-- created on 2025-05-17
-- updated on 2026-11-29
