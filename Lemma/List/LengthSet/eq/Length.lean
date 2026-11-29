module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
-- given
  (x : List α)
  (d : ℕ)
  (a : α) :
-- imply
  (x.set d a).length = x.length := by
-- proof
  apply List.length_set


-- created on 2025-07-05
-- updated on 2026-11-29
