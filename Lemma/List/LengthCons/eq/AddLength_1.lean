module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
-- given
  (a : α)
  (l : List α) :
-- imply
  (a :: l).length = l.length + 1 := by
-- proof
  apply List.length_cons


-- created on 2026-07-11
-- updated on 2026-11-29
