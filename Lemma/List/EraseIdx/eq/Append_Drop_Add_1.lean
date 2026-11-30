module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
-- given
  (s : List α)
  (i : ℕ) :
-- imply
  s.eraseIdx i = s.take i ++ s.drop (i + 1) := by
-- proof
  apply List.eraseIdx_eq_take_drop_succ


-- created on 2025-10-03
-- updated on 2026-11-29
